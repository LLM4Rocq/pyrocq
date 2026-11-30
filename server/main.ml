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
  let i = Unix.in_channel_of_descr (Unix.dup ~cloexec:true Unix.stdin)
  and o = Unix.out_channel_of_descr (Unix.dup ~cloexec:true Unix.stdout) in
  let null = Unix.openfile "/dev/null" [ Unix.O_RDONLY ] 0 in
  Unix.dup2 null Unix.stdin;
  Unix.close null;
  Unix.dup2 Unix.stderr Unix.stdout;
  set_binary_mode_in i true;
  set_binary_mode_out o true;
  (i, o)

let send line =
  output_string proto_out line;
  output_char proto_out '\n';
  flush proto_out

(* ------------------------------------------------------------------------ *)
(* Errors                                                                   *)

exception Rpc_error of int * string

(* Codes kept from petanque where clients already rely on them. *)
let rocq_error = -32003          (* Rocq rejected the command *)
let theorem_not_found = -32006
let unknown_state = -32001
let invalid_request = -32600
let method_not_found = -32601
let invalid_params = -32602
let parse_error = -32700

let fail code msg = raise (Rpc_error (code, msg))

(* ------------------------------------------------------------------------ *)
(* States                                                                   *)

(* A state, the workspace it belongs to (whose load path is active while
   running commands on it), and what Rocq printed while producing it. *)
type entry = {
  st : Vernacstate.t;
  ws : Rocq.workspace;
  finished : bool;
  feedback : (int * string) list;
}

let states : (int, entry) Hashtbl.t = Hashtbl.create 1024
let next_id = ref 0

let register ?(feedback = []) ~ws st =
  incr next_id;
  Hashtbl.replace states !next_id { st; ws; finished = Rocq.proof_finished st; feedback };
  !next_id

let lookup id =
  match Hashtbl.find_opt states id with
  | Some e -> e
  | None -> fail unknown_state (Printf.sprintf "unknown state %d" id)

let state id : P.state =
  let e = lookup id in
  { st = id; proof_finished = e.finished; feedback = e.feedback; generation = 0 }

(* ------------------------------------------------------------------------ *)
(* Workspace and documents                                                  *)

let origin = Sys.getcwd ()
let absolute p = if Filename.is_relative p then Filename.concat origin p else p

(* Workspaces registered by set_workspace, and the last one set. A file
   belongs to the registered workspace whose directory contains it (the
   deepest one), else to the last one set, as with petanque. Several
   workspaces live side by side: switching never invalidates a state. *)
let workspaces : (string, Rocq.workspace) Hashtbl.t = Hashtbl.create 8
let current : Rocq.workspace option ref = ref None

let set_workspace dir =
  let dir = absolute dir in
  let ws =
    match Hashtbl.find_opt workspaces dir with
    | Some ws -> ws
    | None ->
      let ws = Rocq.workspace dir in
      Hashtbl.replace workspaces dir ws;
      ws
  in
  current := Some ws

let current_workspace () =
  match !current with
  | Some ws -> ws
  | None ->
    set_workspace origin;
    Stdlib.Option.get !current

let workspace_of_file path =
  let inside (ws : Rocq.workspace) =
    String.starts_with ~prefix:(Filename.concat ws.dir "") path in
  Hashtbl.fold
    (fun _ (ws : Rocq.workspace) best ->
       match best with
       | Some (b : Rocq.workspace) when String.length b.dir >= String.length ws.dir -> best
       | _ -> if inside ws then Some ws else best)
    workspaces None
  |> function Some ws -> ws | None -> current_workspace ()

let docs : (string, Doc.t) Hashtbl.t = Hashtbl.create 16

let read_file p =
  try In_channel.with_open_bin p In_channel.input_all
  with Sys_error m -> fail invalid_params m

let doc path =
  let path = absolute path in
  let text = read_file path in
  let ws = workspace_of_file path in
  let d =
    match Hashtbl.find_opt docs path with
    | Some d when d.Doc.ws != ws -> Doc.make ~ws ~path ~text ()
    | Some d when d.Doc.text = text -> d
    | Some d -> Doc.update d ~text
    | None -> Doc.make ~ws ~path ~text ()
  in
  Hashtbl.replace docs path d;
  d

let sentence_state (d : Doc.t) (s : Doc.sentence) =
  match s.id with
  | Some id -> id
  | None ->
    let id = register ~feedback:s.feedback ~ws:d.Doc.ws s.after in
    s.id <- Some id;
    id

let root_state (d : Doc.t) =
  match d.root_id with
  | Some id -> id
  | None ->
    let id = register ~ws:d.ws d.root in
    d.root_id <- Some id;
    id

(* ------------------------------------------------------------------------ *)
(* Running commands on a state                                              *)

let feedback msgs = List.map (fun (l, pp) -> (Rocq.level_code l, Rocq.pp_to_string pp)) msgs

(* Parse and run every sentence of [text] from state [st]. The first error
   aborts the run. [timeout] bounds the whole run. *)
let run_text ?timeout st text =
  let pa = Procq.Parsable.make (Gramlib.Stream.of_string text) in
  let t0 = Unix.gettimeofday () in
  let rec loop st fb =
    match Rocq.parse st pa with
    | Rocq.End_of_input -> (st, List.rev fb)
    | Rocq.Syntax_error (_, iexn) -> fail rocq_error (Rocq.error_message iexn)
    | Rocq.Sentence (_, vc) ->
      let timeout =
        Option.map (fun t -> Float.max 0.05 (t -. (Unix.gettimeofday () -. t0))) timeout in
      let r, msgs = Rocq.exec ?timeout st vc in
      let fb = List.rev_append (feedback msgs) fb in
      (match r with
       | Ok st' -> loop st' fb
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

let position d off : P.position =
  let line, character = Doc.position d off in
  { line; character }

let range d (bp, ep) : P.range = { start = position d bp; end_ = position d ep }

let rec toc_element d (e : Doc.toc_element) : P.toc_element =
  { name = { v = e.name; range = range d e.name_range };
    range = range d e.range; detail = e.detail; kind = e.kind;
    children = (match e.children with [] -> None | l -> Some (List.map (toc_element d) l)) }

(* ------------------------------------------------------------------------ *)
(* Methods                                                                  *)

let empty = `Assoc []

(* [params] is the JSON text of the request's params; the result is the
   JSON text of its result. *)
let handle meth params =
  let decode of_string =
    try of_string params with
    | Atdgen_runtime.Oj_run.Error m | Yojson.Json_error m -> fail invalid_params m
  in
  match meth with
  | "initialize" ->
    let p = decode J.initialize_params_of_string in
    Option.iter set_workspace p.workspace;
    J.string_of_initialize_response
      { server = "pyrocq-server"; version; rocq_version = Coq_config.version;
        workspace = Stdlib.Option.map (fun (ws : Rocq.workspace) -> ws.dir) !current }
  | "set_workspace" ->
    let p = decode J.set_workspace_params_of_string in
    set_workspace p.dir;
    J.string_of_set_workspace_response empty
  | "start" ->
    let p = decode J.start_params_of_string in
    let d = doc p.file in
    (match Doc.find_theorem d p.thm with
     | None -> fail theorem_not_found (Printf.sprintf "Theorem not found: %s" p.thm)
     | Some { error = Some m; _ } -> fail rocq_error m
     | Some s -> J.string_of_start_response (state (sentence_state d s)))
  | "run" ->
    let p = decode J.run_params_of_string in
    let e = lookup p.st in
    Rocq.activate e.ws;
    let st, feedback = run_text ?timeout:p.timeout e.st p.tac in
    J.string_of_run_response (state (register ~feedback ~ws:e.ws st))
  | "goals" ->
    let p = decode J.goals_params_of_string in
    J.string_of_goals_response (goals (lookup p.st).st)
  | "get_state_at_pos" ->
    let p = decode J.get_state_at_pos_params_of_string in
    let d = doc p.file in
    let off = Doc.offset d ~line:p.position.line ~character:p.position.character in
    let id = match Doc.sentence_at d off with Some s -> sentence_state d s | None -> root_state d in
    J.string_of_get_state_at_pos_response (state id)
  | "get_root_state" ->
    let p = decode J.get_root_state_params_of_string in
    J.string_of_get_root_state_response (state (root_state (doc p.file)))
  | "toc" ->
    let p = decode J.toc_params_of_string in
    let d = doc p.file in
    J.string_of_toc_response
      (List.map (fun (name, elems) -> (name, List.map (toc_element d) elems)) (Doc.toc d))
  | "state_hash" ->
    let p = decode J.state_hash_params_of_string in
    J.string_of_state_hash_response
      (Hashtbl.hash (J.string_of_goals_response (goals (lookup p.st).st)))
  | "release" ->
    let p = decode J.release_params_of_string in
    List.iter (Hashtbl.remove states) p.states;
    J.string_of_release_response empty
  | "shutdown" -> J.string_of_shutdown_response empty
  | m -> fail method_not_found ("unknown method: " ^ m)

(* ------------------------------------------------------------------------ *)
(* JSON-RPC loop                                                            *)

let reply id result =
  Printf.sprintf {|{"jsonrpc":"2.0","id":%s,"result":%s}|} (Yojson.Safe.to_string id) result

let reply_error id code message =
  Printf.sprintf {|{"jsonrpc":"2.0","id":%s,"error":%s}|} (Yojson.Safe.to_string id)
    (J.string_of_error { code; message })

let serve () =
  let rec loop () =
    match In_channel.input_line proto_in with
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
      if meth <> "shutdown" then loop ()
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
  (match !ws with Some d -> set_workspace d | None -> ());
  serve ()
