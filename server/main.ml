(* pyrocq-server: newline-delimited JSON-RPC 2.0 on stdin/stdout. Requests
   are read from and answered on private copies of the standard descriptors;
   Rocq itself sees /dev/null as stdin and stderr as stdout, so nothing it
   prints can corrupt the protocol.

   Parameters and results are read and written only through the code that
   atdgen generates from protocol.atd (modules Protocol_t and Protocol_j). *)

module P = Protocol_t
module J = Protocol_j

let version = "0.1.0"

let proto_in, proto_out =
  let i = Unix.dup ~cloexec:true Unix.stdin
  and o = Unix.out_channel_of_descr (Unix.dup ~cloexec:true Unix.stdout) in
  let null = Unix.openfile "/dev/null" [ Unix.O_RDONLY ] 0 in
  Unix.dup2 null Unix.stdin;
  Unix.close null;
  Unix.dup2 Unix.stderr Unix.stdout;
  set_binary_mode_out o true;
  (i, o)

let send line =
  output_string proto_out line;
  output_char proto_out '\n';
  flush proto_out

(* Requests are read from [proto_in] through [unread]: what was read and
   not consumed yet. Unlike the buffer of an in_channel, it can be looked
   at (see [request_waiting]). *)
let unread = ref ""
let chunk = Bytes.create 65536

(* The next line (without its newline), None at end of input. *)
let input_line () =
  let line = Buffer.create 256 in
  let rec go () =
    match String.index_opt !unread '\n' with
    | Some i ->
      Buffer.add_substring line !unread 0 i;
      unread := String.sub !unread (i + 1) (String.length !unread - i - 1);
      Some (Buffer.contents line)
    | None -> (
      Buffer.add_string line !unread;
      unread := "";
      match Unix.read proto_in chunk 0 (Bytes.length chunk) with
      | 0 -> if Buffer.length line = 0 then None else Some (Buffer.contents line)
      | n ->
        unread := Bytes.sub_string chunk 0 n;
        go ()
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> go ())
  in
  go ()

(* True when the client already sent more (a request, or the end of its
   input): read but not consumed, or ready to be read. *)
let request_waiting () =
  !unread <> ""
  ||
  match Unix.select [ proto_in ] [] [] 0. with
  | r, _, _ -> r <> []
  | exception Unix.Unix_error _ -> false

(* PYROCQ_DEBUG set: the server reports on stderr what it does between
   requests (see [reclaim]). *)
let debug = Sys.getenv_opt "PYROCQ_DEBUG" <> None
let log m = if debug then prerr_endline ("pyrocq-server: " ^ m)

(* ------------------------------------------------------------------------ *)
(* Errors                                                                   *)

exception Rpc_error of int * string

(* Codes kept from petanque where clients already rely on them. *)
let rocq_error = -32003          (* Rocq rejected the command *)
let timeout = -32004             (* the request ran out of time *)
let theorem_not_found = -32006
let memory_limit = -32007        (* a command of the request hit the memory limit *)
let unknown_state = -32001
let invalid_request = -32600
let method_not_found = -32601
let invalid_params = -32602
let parse_error = -32700

let fail code msg = raise (Rpc_error (code, msg))

(* ------------------------------------------------------------------------ *)
(* States                                                                   *)

(* A state, the workspace it belongs to (whose load path is active while
   running commands on it), what Rocq printed while producing it, and for
   a document state, the errors of the document up to it. *)
type entry = {
  st : Vernacstate.t;
  ws : Project.workspace;
  finished : bool;
  feedback : (int * string) list;
  diagnostics : P.diagnostic list;
}

let states : (int, entry) Hashtbl.t = Hashtbl.create 1024
let next_id = ref 0

let register ?(feedback = []) ?(diagnostics = []) ~ws st =
  incr next_id;
  Hashtbl.replace states !next_id
    { st; ws; finished = Rocq.proof_finished st; feedback; diagnostics };
  !next_id

let lookup id =
  match Hashtbl.find_opt states id with
  | Some e -> e
  | None -> fail unknown_state (Printf.sprintf "unknown state %d" id)

let state id : P.state =
  let e = lookup id in
  { st = id; proof_finished = e.finished; feedback = e.feedback; diagnostics = e.diagnostics;
    generation = 0 }

(* ------------------------------------------------------------------------ *)
(* Workspace and documents                                                  *)

let origin = Sys.getcwd ()
let absolute p = if Filename.is_relative p then Filename.concat origin p else p

(* Workspaces registered by set_workspace, and the last one set. A file
   belongs to the registered workspace whose directory contains it (the
   deepest one), else to the last one set, as with petanque. Several
   workspaces live side by side: switching never invalidates a state.

   The project file is read again by every set_workspace: when its
   arguments changed, a new workspace replaces the old one (the documents
   of the old one are checked again on their next use; its states keep
   their load path). *)
let workspaces : (string, Project.workspace) Hashtbl.t = Hashtbl.create 8
let current : Project.workspace option ref = ref None

let set_workspace dir =
  let dir = absolute dir in
  let args, warnings =
    try Project.project_args dir
    with Project.Bad_project _ as e -> fail invalid_params (Rocq.error_message (Exninfo.capture e))
  in
  let ws =
    match Hashtbl.find_opt workspaces dir with
    | Some ws when ws.args = args -> ws
    | _ ->
      let ws = Project.workspace ~args ~warnings dir in
      Hashtbl.replace workspaces dir ws;
      ws
  in
  current := Some ws;
  ws

let current_workspace () =
  match !current with Some ws -> ws | None -> set_workspace origin

let workspace_of_file path =
  let inside (ws : Project.workspace) =
    String.starts_with ~prefix:(Filename.concat ws.dir "") path in
  Hashtbl.fold
    (fun _ (ws : Project.workspace) best ->
       match best with
       | Some (b : Project.workspace) when String.length b.dir >= String.length ws.dir -> best
       | _ -> if inside ws then Some ws else best)
    workspaces None
  |> function Some ws -> ws | None -> current_workspace ()

(* The documents checked so far, by absolute path, and when each was last
   used. Their number is bounded (PYROCQ_MAX_DOCUMENTS, default 64): the
   least recently used document is dropped to make room for a new one, and
   so is a document whose file no longer exists (checked when a new
   document is opened, one stat per document, and when the file cannot be
   read). Dropping a document drops the states it kept; the states it
   handed out stay valid until released. *)
let max_documents =
  match Option.bind (Sys.getenv_opt "PYROCQ_MAX_DOCUMENTS") int_of_string_opt with
  | Some n when n > 0 -> n
  | _ -> 64

type cached = { d : Doc.t; used : int }

let docs : (string, cached) Hashtbl.t = Hashtbl.create 16
let clock = ref 0

let make_room () =
  let gone = Hashtbl.fold (fun p _ l -> if Sys.file_exists p then l else p :: l) docs [] in
  List.iter (Hashtbl.remove docs) gone;
  while Hashtbl.length docs >= max_documents do
    let oldest =
      Hashtbl.fold
        (fun p c o -> match o with Some (_, u) when u <= c.used -> o | _ -> Some (p, c.used))
        docs None
    in
    Option.iter (fun (p, _) -> Hashtbl.remove docs p) oldest
  done

let read_file p =
  try In_channel.with_open_bin p In_channel.input_all
  with Sys_error m ->
    Hashtbl.remove docs p;
    fail invalid_params m

let doc path =
  let path = absolute path in
  let text = read_file path in
  let ws = workspace_of_file path in
  let d =
    match Hashtbl.find_opt docs path with
    | Some { d; _ } when d.Doc.ws != ws -> Doc.make ~ws ~path ~text ()
    | Some { d; _ } when d.Doc.text = text -> Doc.refresh d
    | Some { d; _ } -> Doc.refresh (Doc.update d ~text)
    | None ->
      make_room ();
      Doc.make ~ws ~path ~text ()
  in
  incr clock;
  Hashtbl.replace docs path { d; used = !clock };
  d

(* The ids of a document's states are cached in the document; a cached id
   that the client released is registered again (under a new id). *)
let live = function Some id when Hashtbl.mem states id -> Some id | _ -> None

let position d off : P.position =
  let line, character = Doc.position d off in
  { line; character }

let range d (bp, ep) : P.range = { start = position d bp; end_ = position d ep }

let sentence_state (d : Doc.t) (s : Doc.sentence) =
  match live s.id with
  | Some id -> id
  | None ->
    let diagnostics =
      List.map
        (fun (bp, ep, message) : P.diagnostic -> { range = range d (bp, ep); message })
        (Doc.errors_upto d s)
    in
    let id = register ~feedback:s.feedback ~diagnostics ~ws:d.Doc.ws s.after in
    s.id <- Some id;
    id

let root_state (d : Doc.t) =
  match live d.root_id with
  | Some id -> id
  | None ->
    let id = register ~ws:d.ws d.root in
    d.root_id <- Some id;
    id

(* ------------------------------------------------------------------------ *)
(* Running commands on a state                                              *)

let feedback msgs = List.map (fun (l, pp) -> (Rocq.level_code l, Rocq.pp_to_string pp)) msgs

(* The error of an interrupted request. *)
let interrupted iexn = fail timeout (Rocq.error_message iexn)

(* Parse and run every sentence of [text] from state [st]. The first error
   aborts the run. [budget] bounds the whole run. *)
let run_text ?budget st text =
  let pa = Procq.Parsable.make (Gramlib.Stream.of_string text) in
  let rec loop st fb =
    match Rocq.parse st pa with
    | Rocq.End_of_input -> (st, List.rev fb)
    | Rocq.Syntax_error (_, iexn) -> fail rocq_error (Rocq.error_message iexn)
    | Rocq.Sentence (_, vc) ->
      let r, msgs, _ = Rocq.exec ?budget st vc in
      let fb = List.rev_append (feedback msgs) fb in
      (match r with
       | Ok st' -> loop st' fb
       | Error iexn when Rocq.interrupted iexn -> interrupted iexn
       | Error iexn when Rocq.memory_exceeded iexn -> fail memory_limit (Rocq.error_message iexn)
       | Error iexn -> fail rocq_error (Rocq.error_message iexn))
  in
  loop st []

(* ------------------------------------------------------------------------ *)
(* Conversions to protocol types                                            *)

let goal (g : Rocq.goal) : P.goal =
  { hyps = List.map (fun (h : Rocq.hyp) : P.goal_hyp -> { names = h.names; def_ = h.def; ty = h.ty }) g.hyps;
    ty = g.concl }

let goals st : P.goals_response =
  Option.map
    (fun (g : Rocq.goals) : P.goals ->
       let l = List.map goal in
       { goals = l g.focused; stack = List.map (fun (a, b) -> (l a, l b)) g.stack;
         shelf = l g.shelf; given_up = l g.given_up })
    (Rocq.goals st)

(* A hash of the goals of [st], as printed: 62 bits of their MD5. *)
let state_hash st =
  let d = Digest.string (J.string_of_goals_response (goals st)) in
  Int64.to_int (String.get_int64_le d 0) land ((1 lsl 62) - 1)

let rec toc_element d (e : Doc.toc_element) : P.toc_element =
  { name = { v = e.name; range = range d e.name_range };
    range = range d e.range; detail = e.detail; kind = e.kind;
    children = (match e.children with [] -> None | l -> Some (List.map (toc_element d) l)) }

(* ------------------------------------------------------------------------ *)
(* Methods                                                                  *)

let empty = `Assoc []

(* The budget of a request with a [timeout] parameter: unbounded without. *)
let budget = Option.map Rocq.budget

(* One typed function per method of protocol.atd. The record type and the
   decoding/encoding around each function are generated (Methods, from
   tools/gen_methods.ml): a method missing here, or a handler of the wrong
   type, does not compile. *)
let handlers : Methods.handlers =
  { initialize =
      (fun p ->
         Option.iter (fun d -> ignore (set_workspace d)) p.workspace;
         { server = "pyrocq-server"; version; rocq_version = Coq_config.version;
           workspace = Stdlib.Option.map (fun (ws : Project.workspace) -> ws.dir) !current;
           warnings = (match !current with Some ws -> ws.warnings | None -> []) });
    set_workspace = (fun p -> { warnings = (set_workspace p.dir).warnings });
    start =
      (fun p ->
         let d = doc p.file in
         match Doc.find_theorem ?budget:(budget p.timeout) d p.thm with
         | None -> fail theorem_not_found (Printf.sprintf "Theorem not found: %s" p.thm)
         | Some { error = Some (_, _, m); _ } -> fail rocq_error m
         | Some s -> state (sentence_state d s));
    run =
      (fun p ->
         let e = lookup p.st in
         Project.activate e.ws;
         let st, feedback = run_text ?budget:(budget p.timeout) e.st p.tac in
         state (register ~feedback ~ws:e.ws st));
    goals = (fun p -> goals (lookup p.st).st);
    get_state_at_pos =
      (fun p ->
         let d = doc p.file in
         let off = Doc.offset d ~line:p.position.line ~character:p.position.character in
         let s = Doc.sentence_at ?budget:(budget p.timeout) d off in
         state (match s with Some s -> sentence_state d s | None -> root_state d));
    get_root_state = (fun p -> state (root_state (doc p.file)));
    toc =
      (fun p ->
         let d = doc p.file in
         List.map
           (fun (name, elems) -> (name, List.map (toc_element d) elems))
           (Doc.toc ?budget:(budget p.timeout) d));
    state_hash = (fun p -> state_hash (lookup p.st).st);
    release =
      (fun p ->
         List.iter (Hashtbl.remove states) p.states;
         empty);
    shutdown = (fun _ -> empty) }

(* [params] is the JSON text of the request's params; the result is the
   JSON text of its result. *)
let handle meth params =
  try Methods.dispatch handlers meth params with
  | Methods.Unknown_method m -> fail method_not_found ("unknown method: " ^ m)
  | Methods.Invalid_params m -> fail invalid_params m
  | Doc.Interrupted iexn -> interrupted iexn

(* ------------------------------------------------------------------------ *)
(* Reclaiming memory                                                        *)

(* Rocq's GC settings (space_overhead 200) suit a short-lived rocq compile,
   and the major GC lags far behind a server that drops documents and
   checks new ones: the major heap grew to five times what was live. After
   each request, when the major heap has doubled since the last collection
   forced here, collect (and compact, which gives free memory back to the
   system): its cost, proportional to the live heap (a quarter of a second
   for Arith's), is paid at most once per doubling, and never below 256 MB.
   This keeps a server that checks one-off files at a few hundred MB.

   It is paid outside any request's budget: when the client already sent
   its next request, collecting is postponed until after that request, so
   that the request is not delayed past what the client waits for. *)
let collected_heap = ref 0

let reclaim () =
  let heap = (Gc.quick_stat ()).heap_words in
  if heap > max (2 * !collected_heap) (256 * 1024 * 1024 / (Sys.word_size / 8)) then
    if request_waiting () then log "compaction postponed: a request is waiting"
    else begin
      Gc.compact ();
      collected_heap := (Gc.quick_stat ()).heap_words;
      log "compacted"
    end

(* ------------------------------------------------------------------------ *)
(* JSON-RPC loop                                                            *)

let reply id result =
  Printf.sprintf {|{"jsonrpc":"2.0","id":%s,"result":%s}|} (Yojson.Safe.to_string id) result

let reply_error id code message =
  Printf.sprintf {|{"jsonrpc":"2.0","id":%s,"error":%s}|} (Yojson.Safe.to_string id)
    (J.string_of_error { code; message })

let serve () =
  let rec loop () =
    match input_line () with
    | None -> ()
    | Some line when String.trim line = "" -> loop ()
    | Some line ->
      let meth, answer =
        match Yojson.Safe.from_string line with
        | exception Yojson.Json_error m -> ("", reply_error `Null parse_error ("parse error: " ^ m))
        | `Assoc fields -> (
          let field k = Stdlib.Option.value (List.assoc_opt k fields) ~default:`Null in
          let id = field "id" in
          match field "method" with
          | `String meth ->
            let params = match field "params" with `Null -> "{}" | p -> Yojson.Safe.to_string p in
            ( meth,
              try reply id (handle meth params) with
              | Rpc_error (c, m) -> reply_error id c m
              | e -> reply_error id rocq_error (Rocq.error_message (Exninfo.capture e)) )
          | _ -> ("", reply_error id invalid_request "invalid request: method must be a string"))
        | _ -> ("", reply_error `Null invalid_request "invalid request: not an object")
      in
      send answer;
      if meth <> "shutdown" then (reclaim (); loop ())
  in
  loop ()

let () =
  let ws = ref None in
  Arg.parse
    [ ( "--workspace", Arg.String (fun d -> ws := Some d),
        "DIR workspace (load path from its _RocqProject/_CoqProject)" );
      ( "--version",
        Arg.Unit
          (fun () ->
             send (Printf.sprintf "pyrocq-server %s (Rocq %s)" version Coq_config.version);
             exit 0),
        " print the versions of pyrocq-server and Rocq, and exit" ) ]
    (fun a -> raise (Arg.Bad ("unexpected argument " ^ a)))
    "pyrocq-server [--workspace DIR]";
  List.iter
    (fun s -> Sys.set_signal s (Sys.Signal_handle (fun _ -> exit 0)))
    [ Sys.sigterm; Sys.sighup ];
  (* A workspace that cannot be set fails every request that needs it. *)
  (match !ws with
   | Some d -> (try ignore (set_workspace d) with Rpc_error (_, m) -> prerr_endline m)
   | None -> ());
  serve ()
