(* Thin layer over the rocq-runtime API: initialisation, workspaces,
   parsing, guarded execution of one sentence against an explicit state,
   and goal views. Every function takes the state it works on explicitly;
   the global Rocq state is only a scratch area. *)

module V = Vernacexpr

(* ------------------------------------------------------------------------ *)
(* Initialisation                                                           *)

(* Rocq finds its library relative to the executable; ours may live in a
   build tree, so point it at the installation findlib knows. *)
let coqlib_args () =
  match Boot.Util.getenv_rocq "LIB" with
  | Some _ -> []
  | None -> (
    try
      Findlib.init ();
      [ "-coqlib";
        Filename.concat (Filename.dirname (Findlib.package_directory "rocq-runtime")) "coq" ]
    with _ -> [])

(* Rocq's options from [args], and the arguments Rocq does not know. *)
let parse_args args =
  Coqinit.parse_arguments ~initial_args:Coqargs.default
    ~parse_extra:(fun _ extra -> (extra, [])) (coqlib_args () @ args)

(* The state after the process-wide initialisation, before any document:
   every document's root starts from it. *)
let base_state : Vernacstate.t option ref = ref None

(* The load path entries every workspace shares (Rocq's own library). *)
let base_load_paths : string list ref = ref []

let physical_load_paths () = List.map Loadpath.physical (Loadpath.get_load_paths ())

let init () =
  match !base_state with
  | Some st -> st
  | None ->
    Coqinit.init_ocaml ();
    let usage =
      Boot.Usage.{ executable_name = "pyrocq-server"; extra_args = ""; extra_options = "" } in
    Coqinit.init_runtime ~usage (fst (parse_args []));
    base_load_paths := physical_load_paths ();
    let st = Vernacstate.freeze_full_state () in
    base_state := Some st;
    st

(* ------------------------------------------------------------------------ *)
(* Workspaces                                                               *)

(* A workspace: a directory, the arguments of the _RocqProject (or
   _CoqProject) found by walking up from it, the Rocq options they set, and
   the warnings reading them gave (deprecated or unknown arguments). *)
type workspace = { dir : string; args : string list; opts : Coqargs.t; warnings : string list }

(* A project file that Rocq cannot use: the file, and why. *)
exception Bad_project of string * string

let () =
  CErrors.register_handler (function
    | Bad_project (f, m) -> Some Pp.(str "invalid project file " ++ str f ++ str ": " ++ str m)
    | _ -> None)

(* Rocq's readers of project files and of command-line options exit the
   process on some errors (say a bare "-impredicative-set" in the file, or
   "-arg -w" without its value). Read the project file [f] in a child
   process: the arguments for Rocq and the warnings reading it gave, or why
   it cannot be used. The child sends back its result marshalled over a
   pipe; when it exits instead, what it printed is the reason. *)

(* The contents of [fds], each read to end of file, concurrently: a writer
   blocked on a full pipe never waits for a reader blocked on another. *)
let read_to_end fds =
  let bufs = List.map (fun fd -> (fd, Buffer.create 4096)) fds in
  let chunk = Bytes.create 65536 in
  let rec loop pending =
    if pending <> [] then begin
      let ready =
        match Unix.select pending [] [] (-1.) with
        | r, _, _ -> r
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> []
      in
      let finished fd =
        match Unix.read fd chunk 0 (Bytes.length chunk) with
        | 0 -> true
        | n ->
          Buffer.add_subbytes (List.assoc fd bufs) chunk 0 n;
          false
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> false
      in
      let eof = List.filter finished ready in
      loop (List.filter (fun fd -> not (List.mem fd eof)) pending)
    end
  in
  loop fds;
  List.map (fun (_, b) -> Buffer.contents b) bufs

let rec wait_child pid =
  match Unix.waitpid [] pid with
  | _ -> ()
  | exception Unix.Unix_error (Unix.EINTR, _, _) -> wait_child pid

let read_project f : (string list * string list, string) result =
  (* [r]/[w]: the marshalled result; [pr]/[pw]: what the child prints. *)
  let r, w = Unix.pipe ~cloexec:true () in
  let pr, pw = Unix.pipe ~cloexec:true () in
  match Unix.fork () with
  | 0 ->
    Unix.dup2 pw Unix.stdout;
    Unix.dup2 pw Unix.stderr;
    let result =
      try
        let warnings = ref [] in
        let warning_fn m = warnings := (f ^ ": " ^ m) :: !warnings in
        let p = CoqProject_file.read_project_file ~warning_fn f in
        (* Directories come out absolute and canonical. *)
        let args = CoqProject_file.coqtop_args_from_project p in
        ignore (Coqargs.parse_args ~init:Coqargs.default args);
        Ok (args, List.rev !warnings)
      with
      | CoqProject_file.Parsing_error m | CoqProject_file.UnableToOpenProjectFile m -> Error m
      | e -> Error (Pp.string_of_ppcmds (CErrors.print e))
    in
    let oc = Unix.out_channel_of_descr w in
    Marshal.to_channel oc (result : (string list * string list, string) result) [];
    close_out oc;
    Unix._exit 0
  | pid ->
    Unix.close w;
    Unix.close pw;
    (* Both pipes are read until the child closes them (when it exits): its
       result can be larger than a pipe holds. The child is always reaped. *)
    let marshalled, printed =
      Fun.protect
        ~finally:(fun () ->
          Unix.close r;
          Unix.close pr;
          wait_child pid)
        (fun () ->
          match read_to_end [ r; pr ] with
          | [ m; p ] -> (m, p)
          | _ -> assert false)
    in
    match (Marshal.from_string marshalled 0 : (string list * string list, string) result) with
    | v -> v
    | exception (Failure _ | Invalid_argument _) ->
      (* The child exited before answering in full: what Rocq printed is
         why. *)
      let m = String.trim printed in
      Error (if m = "" then "the reader of project files exited" else m)

(* Arguments of the project file above [dir] (directories made absolute),
   and the warnings reading the file gave. Raises Bad_project when the file
   cannot be read or used. *)
let project_args dir =
  let find n = CoqProject_file.find_project_file ~from:dir ~projfile_name:n in
  match find "_RocqProject", find "_CoqProject" with
  | Some f, _ | None, Some f -> (
    match read_project f with Ok r -> r | Error m -> raise (Bad_project (f, m)))
  | None, None -> ([], [])

(* The workspace of [dir], given the arguments of its project file and the
   warnings reading it gave. *)
let workspace ~args ~warnings dir =
  ignore (init ());
  let opts, unknown = parse_args args in
  let warnings =
    if unknown = [] then warnings
    else warnings @ [ "unknown arguments, ignored: " ^ String.concat " " unknown ] in
  (* OCaml plugin directories (-I) cannot be removed again: they accumulate. *)
  List.iter Mltop.add_ml_dir opts.Coqargs.pre.ml_includes;
  { dir; args; opts; warnings }

(* The load path is global to the process, not part of a state: before
   running anything for a workspace, make it exactly Rocq's own entries plus
   that workspace's. The workspace's entries are those Rocq's per-document
   initialisation adds for its options: -Q/-R, and -package (9.3 on). It
   also sets the kernel flags of the current state, which are overwritten
   when a state is unfrozen, and process-wide settings of the workspace
   (output directories). *)
let active : workspace option ref = ref None

let activate ws =
  match !active with
  | Some a when a == ws -> ()
  | _ ->
    active := None;
    List.iter
      (fun p -> if not (List.mem p !base_load_paths) then Loadpath.remove_load_path p)
      (physical_load_paths ());
    Coqinit.init_document ws.opts;
    active := Some ws

(* The library name of [file], as Rocq computes it: the logical path of
   its directory (empty outside the load path), then its base name; when
   the base name is not an identifier, the toplevel name of the options
   (Top by default). *)
let library_name ws file =
  activate ws;
  try Coqinit.dirpath_of_top (Coqargs.TopPhysical file)
  with e when CErrors.noncritical e -> Coqinit.dirpath_of_top ws.opts.config.logic.toplevel_name

(* ------------------------------------------------------------------------ *)
(* Files of loaded libraries                                                *)

(* What identifies the contents of a file cheaply: its inode, size and
   modification time; None when it is missing. *)
type stamp = (int * int * float) option

let stamp file =
  match Unix.stat file with
  | s -> Some (s.st_ino, s.st_size, s.st_mtime)
  | exception Unix.Unix_error _ -> None

(* What a sentence depends on in the file system: a compiled library file
   (.vo, or .vos when Rocq loads those) and its stamp when the sentence
   was checked; a library Rocq asked for but the load path did not resolve
   (a dependency of a library being loaded); or a library a failed Require
   named but the load path did not resolve (the root of its "From", and its
   name). *)
type dep =
  | File of string * stamp
  | Absent of Names.DirPath.t
  | Missing of Names.DirPath.t option * Libnames.qualid

let file f = File (f, stamp f)

(* Whether [dep] changed since it was recorded: a file was rewritten,
   replaced or removed, or a missing library now resolves (in the load path
   currently active). A stat or a lookup, no loading. *)
let changed = function
  | File (f, st) -> stamp f <> st
  | Absent dp -> Result.is_ok (Loadpath.locate_absolute_library dp)
  | Missing (root, qid) -> Result.is_ok (Loadpath.locate_qualified_library ?root qid)

(* ------------------------------------------------------------------------ *)
(* Loading compiled libraries                                               *)

(* Rocq loads a library through an [intern] function, given to every
   command, that reads it from disk; every document (and every state
   lineage) that requires it would read it again and keep its own copy.
   [intern] reads each library file once per process instead: it keeps the
   loaded library with where it was read from (see [origin]), and returns
   it again while the load path still resolves the library to that file
   and the file is unchanged. A rebuilt file is read again (and replaces
   the old entry); failures are not kept.

   Sharing is safe: a [Library.library_t] is never modified once loaded
   (immutable records of kernel and library objects; the VM code segment is
   memoised on first use), and within one document Rocq already shares it
   between every state after the Require. What a hit does not repeat: the
   warning a deprecated library gives when required transitively (off by
   default) is given once.

   But reading a library file also registers, under the library's name,
   its file and its table of opaque proofs, in process-wide tables of
   [Library] that no state saves: [Print] or [Print Assumptions] read an
   opaque proof from the table registered last under that name. Another
   file of the same name (another workspace), or the same file rebuilt,
   would answer for a state that loaded the library from elsewhere. Rocq
   offers no way to save or restore these entries: reading a file again
   ([Library.intern_from_file]) is the only way to set them. So the cache
   holds, for each library name, the library whose file those tables
   point at; each state records where every library it loaded came from
   ([loaded_from], saved with the state); and before running a command,
   [sync_libraries] reads again the file of each library of the state for
   which the tables point elsewhere. When that file has changed on disk
   since the state loaded it, its opaque proofs are gone: unless the
   tables hold the same opaque proofs, commands on that state are refused
   rather than answered from another file.

   Rocq asks [intern] for each library a command loads that its state has
   not loaded yet (the libraries it names and their dependencies), and only
   for those: [intern] records each one in [loads], loaded or not, as the
   sentence's dependencies. A miss reads the file as Rocq's own
   [Vernacinterp.fs_intern] does (locate, then [Library.intern_from_file],
   which catches read errors and gives the provenance), except for the
   [FileDependency] and [FileLoaded] feedback that nothing here listens to. *)
module Dirpath_table = Hashtbl.Make (Names.DirPath)
module Dirpath_map = Map.Make (Names.DirPath)

(* Where a library was read from: its file, the file's stamp, and the
   digest of the file's table of opaque proofs (None when it was not read
   in full). *)
type origin = { file : string; stamp : stamp; opaques : Digest.t option }

(* The digest of the table of opaque proofs of a compiled library file, as
   recorded in the file's index (no proof is read). *)
let opaques_segment : unit ObjFile.id = ObjFile.make_id "opaques"

let opaques_digest file =
  match ObjFile.open_in ~file with
  | exception e when CErrors.noncritical e -> None
  | ch ->
    Fun.protect
      ~finally:(fun () -> ObjFile.close_in ch)
      (fun () ->
         match ObjFile.get_segment ch ~segment:opaques_segment with
         | seg -> Some seg.hash
         | exception e when CErrors.noncritical e -> None)

(* The libraries read so far: for each name, the library the process-wide
   tables of [Library] point at (the last one read), and its origin. *)
let libraries : (origin * Library.library_t) Dirpath_table.t = Dirpath_table.create 64

(* Incremented whenever the tables of [Library] change. *)
let epoch = ref 0

(* Read the library [dp] from [file], whose stamp is [stamp]: Rocq's tables
   now point at it. *)
let read_library dp file stamp =
  incr epoch;
  let r, provenance = Library.intern_from_file file in
  let r =
    match r with
    | Ok lib when stamp <> None ->
      let o = { file; stamp; opaques = opaques_digest file } in
      Dirpath_table.replace libraries dp (o, lib);
      Ok (o, lib)
    | Ok lib ->
      Dirpath_table.remove libraries dp;
      Ok ({ file; stamp; opaques = None }, lib)
    | Error e ->
      Dirpath_table.remove libraries dp;
      Error e
  in
  (r, provenance)

(* For each library a state loaded, where it came from: saved with the
   state (in the summary of the syntactic stage, where Rocq records the
   libraries a state loaded). *)
let loaded_from, set_loaded_from =
  Compat.synterp_ref ~name:"pyrocq-loaded-from" (Dirpath_map.empty : origin Dirpath_map.t)

let loads : dep list ref = ref []

let intern : Library.Intern.t = fun dp ->
  match Loadpath.locate_absolute_library dp with
  | Error e ->
    loads := Absent dp :: !loads;
    Loadpath.Error.raise dp e
  | Ok file ->
    let st = stamp file in
    loads := File (file, st) :: !loads;
    let r, provenance =
      match Dirpath_table.find_opt libraries dp with
      | Some (o, lib) when o.file = file && o.stamp = st && st <> None -> (Ok (o, lib), ("file", file))
      | _ -> read_library dp file st
    in
    match r with
    | Ok (o, lib) ->
      set_loaded_from (Dirpath_map.add dp o (loaded_from ()));
      (Ok lib, provenance)
    | Error e -> (Error e, provenance)

(* A library of a state cannot be made available again (see
   [sync_libraries]). *)
exception Library_changed of Names.DirPath.t * string

let () =
  CErrors.register_handler (function
    | Library_changed (dp, file) ->
      Some
        Pp.(str "pyrocq cannot run commands on this state: the library " ++ Names.DirPath.print dp
            ++ str " it loaded from " ++ str file
            ++ str " has changed on disk since, and its opaque proofs can no longer be read. \
                    Use a state obtained after the change.")
    | _ -> None)

(* The origins of the libraries of the last state synchronised, and the
   epoch then. *)
let synced = ref (Dirpath_map.empty, -1)

(* Make the process-wide tables of [Library] point at the files the
   libraries of the current state were loaded from. Free when nothing
   changed since the last call for the same libraries; otherwise a lookup
   per library, and a read of the file of each library whose tables point
   elsewhere. Raises Library_changed when such a file changed on disk since
   the state loaded it, unless the tables hold the same opaque proofs. *)
let sync_libraries () =
  let m = loaded_from () in
  let m', e = !synced in
  if not (m == m' && e = !epoch) then begin
    Dirpath_map.iter
      (fun dp o ->
         let current = Option.map fst (Dirpath_table.find_opt libraries dp) in
         match current with
         | Some c when c.file = o.file && c.stamp = o.stamp -> ()
         | _ when o.stamp <> None && stamp o.file = o.stamp -> (
           match read_library dp o.file o.stamp with
           | Ok _, _ -> ()
           | Error _, _ -> raise (Library_changed (dp, o.file)))
         | Some c when c.opaques <> None && c.opaques = o.opaques -> ()
         | _ -> raise (Library_changed (dp, o.file)))
      m;
    synced := (m, !epoch)
  end

(* [f ()], and the libraries it asked [intern] for. *)
let recording_loads f =
  loads := [];
  let r = f () in
  let l = List.sort_uniq compare !loads in
  loads := [];
  (r, l)

(* The state before the first sentence of [file] in workspace [ws]: Rocq's
   per-document initialisation (load path, kernel flags), then the library
   of [file] is started (options, Prelude). Also the files of the libraries
   this loaded (Prelude). *)
let document_root ws file =
  let base = init () in
  Vernacstate.unfreeze_full_state base;
  (* Rocq's per-document initialisation, on the base state. *)
  active := None;
  activate ws;
  let (), deps =
    recording_loads (fun () ->
        Coqinit.start_library ~intern ~top:(library_name ws file)
          (Coqargs.injection_commands ws.opts))
  in
  if Compat.silenced_warnings <> [] then
    CWarnings.set_flags
      (String.concat "," (CWarnings.get_flags () :: List.map (( ^ ) "-") Compat.silenced_warnings));
  (Vernacstate.freeze_full_state (), deps)

(* ------------------------------------------------------------------------ *)
(* Messages printed by Rocq during a sentence                               *)

let collected : (Feedback.level * Pp.t) list ref = ref []

let () =
  Feedback.warn_no_listeners := false;
  ignore
    (Feedback.add_feeder (fun fb ->
         match fb.Feedback.contents with
         | Feedback.Message (lvl, _, _, pp) -> collected := (lvl, pp) :: !collected
         | _ -> ()))

(* LSP-style severities, as coq-lsp reports them. *)
let level_code = function
  | Feedback.Error -> 1
  | Feedback.Warning -> 2
  | Feedback.Notice -> 3
  | Feedback.Info -> 4
  | Feedback.Debug -> 5

let pp_to_string pp = Pp.string_of_ppcmds pp

(* ------------------------------------------------------------------------ *)
(* Parsing                                                                  *)

let proof_open (st : Vernacstate.t) = st.interp.lemmas <> None

(* Location of the next token, without consuming it. *)
let next_token_loc =
  Compat.of_parser "pyrocq.next_token" (fun kw strm ->
      ignore (Gramlib.LStream.peek kw strm);
      Compat.peeked_loc strm)

(* Consume tokens up to the next sentence terminator; true at end of input.
   This is Coqloop.parse_to_dot, which the runtime does not export. *)
let skip_to_dot =
  let rec dot kw strm =
    match Compat.lstream_next kw strm with
    | Some (Tok.KEYWORD ("." | "...")) -> false
    | Some Tok.EOI | None -> true
    | Some _ -> dot kw strm
  in
  Compat.of_parser "pyrocq.skip_to_dot" dot

type parsed =
  | Sentence of Loc.t * V.vernac_control
  | Syntax_error of Loc.t * Exninfo.iexn
  | End_of_input

(* Parse the next sentence of [pa] in the grammar of state [st]. *)
let parse st pa =
  Vernacstate.unfreeze_full_state st;
  let mode = if proof_open st then Some (Synterp.get_default_proof_mode ()) else None in
  let start = ref None in
  try
    start := Some (Procq.Entry.parse next_token_loc pa);
    match Procq.Entry.parse (Pvernac.main_entry mode) pa with
    | Some vc ->
      let loc = Option.default (Loc.initial Loc.ToplevelInput) vc.CAst.loc in
      Sentence (loc, vc)
    | None -> End_of_input
  with e when CErrors.noncritical e ->
    let exn = Exninfo.capture e in
    let rec resync () =
      try Procq.Entry.parse skip_to_dot pa with
      | CLexer.Error.E _ -> resync ()
      | _ -> true
    in
    ignore (resync ());
    let stop = Procq.Parsable.loc pa in
    let first =
      match !start, Loc.get_loc (snd exn) with
      | Some l, _ | None, Some l -> l
      | None, None -> stop
    in
    Syntax_error (Loc.merge first stop, exn)

(* ------------------------------------------------------------------------ *)
(* Refused commands                                                         *)

exception Refused of string

let () =
  CErrors.register_handler (function
    | Refused reason -> Some Pp.(str "pyrocq refuses this command: " ++ str reason ++ str ".")
    | _ -> None)

(* Sentences that would rewind the document or read the terminal break the
   explicit-state model and are refused, and so are those that act on the
   server process rather than on a state: changing its working directory
   (for every document) or writing files. *)
let refusal (vc : V.vernac_control) =
  if List.exists Compat.is_redirect vc.v.control then
    Some "Redirect would write a file"
  else
    match vc.v.expr with
    | e when Vernacprop.is_navigation_vernac e || Vernacprop.is_undo e ->
      Some "it would rewind the document"
    | VernacSynPure VernacRestart -> Some "it would rewind the proof"
    | e when Vernacprop.is_debug e -> Some "it would read the terminal"
    | VernacSynterp (VernacChdir (Some _)) ->
      Some "Cd would change the working directory of every document"
    | _ -> None

(* ------------------------------------------------------------------------ *)
(* Guarded execution                                                        *)

exception Timed_out of float

(* A time budget for a request: [total] seconds, ending at [deadline]
   (Unix time). *)
type budget = { total : float; deadline : float }

let budget secs = { total = secs; deadline = Unix.gettimeofday () +. secs }
let exhausted b = Unix.gettimeofday () >= b.deadline
let timed_out b = Exninfo.capture (Timed_out b.total)

let () =
  CErrors.register_handler (function
    | Timed_out s -> Some Pp.(str (Printf.sprintf "Timeout! (after %gs)" s))
    | _ -> None)

(* One idle thread so that OCaml's systhreads tick thread runs: without it
   an alarm arriving while the VM allocates in C is not acted upon. *)
let () = ignore (Thread.create ignore ())

(* memprof-limits guards against runaway allocation: one sentence may grow
   the major heap by PYROCQ_MEMORY_MB (default 4096) over its size when the
   sentence started. *)
let memory_limit_mb =
  match Option.bind (Sys.getenv_opt "PYROCQ_MEMORY_MB") int_of_string_opt with
  | Some n when n > 0 -> n
  | _ -> 4096

let heap_kib () = (Gc.quick_stat ()).heap_words / 1024 * (Sys.word_size / 8)

(* A sentence grew the heap by more than the memory limit (or the system
   ran out of memory): its error, like any error of Rocq's. *)
exception Memory_limit

let () =
  CErrors.register_handler (function
    | Memory_limit ->
      Some
        Pp.(str
              (Printf.sprintf
                 "Memory limit exceeded: the sentence grew the heap by more than %d MB \
                  (PYROCQ_MEMORY_MB)."
                 memory_limit_mb))
    | _ -> None)

(* [f ()] under the memory limit and, when given, what is left of the
   budget (at least 50ms, so that a sentence always gets a chance). *)
let guarded ?budget f =
  Memprof_limits.set_global_memory_limit (heap_kib () + (memory_limit_mb * 1024));
  let timeout = Option.map (fun b -> Float.max 0.05 (b.deadline -. Unix.gettimeofday ())) budget in
  let task () =
    try Ok (f ()) with
    | Control.Timeout -> raise Control.Timeout
    | e when not (Memprof_limits.is_interrupted ()) -> Error (Exninfo.capture e)
  in
  let timed () =
    match timeout with
    | None -> Some (task ())
    | Some t -> Compat.timeout t task
  in
  match Memprof_limits.limit_global_memory timed with
  | Ok (Some (Error (Out_of_memory, _))) | Error _ -> Error (Exninfo.capture Memory_limit)
  | Ok (Some r) -> r
  | Ok None -> Error (timed_out (Stdlib.Option.get budget))
  | exception Out_of_memory -> Error (Exninfo.capture Memory_limit)
  | exception e -> Error (Exninfo.capture e)

(* True when [exec] failed because it was interrupted (budget exhausted)
   rather than because of the sentence itself: running it again with more
   time can succeed. A sentence over the memory limit is not interrupted:
   it fails, like any sentence Rocq rejects. *)
let interrupted ((e, _) : Exninfo.iexn) =
  match e with Timed_out _ | Control.Timeout -> true | _ -> false

(* True when [exec] failed because the sentence hit the memory limit. *)
let memory_exceeded ((e, _) : Exninfo.iexn) = match e with Memory_limit -> true | _ -> false

(* What a Require [vc] that failed also depends on, besides the libraries
   it asked [intern] for ([loaded]): each library it names that never
   reached [intern] (Rocq resolves every name before loading any), as Rocq
   resolves it in the active load path: its file, or the unresolved name,
   so that it is checked again once that changes. Nothing for other
   sentences. *)
let unloaded_named (vc : V.vernac_control) loaded =
  match vc.v.expr with
  | VernacSynterp (VernacRequire (from, _, qids)) ->
    let root =
      Option.map
        (fun q ->
           let dir, id = Libnames.repr_qualid q in
           Libnames.add_dirpath_suffix dir id)
        from
    in
    let was_loaded f = List.exists (function File (f', _) -> f' = f | _ -> false) loaded in
    List.filter_map
      (fun (qid, _) ->
         match Loadpath.locate_qualified_library ?root qid with
         | Ok (_, f) -> if was_loaded f then None else Some (file f)
         | Error _ -> Some (Missing (root, qid)))
      qids
  | _ -> []

(* Run one sentence on [st], within [budget] when given. Returns the new
   state or the error, the messages Rocq printed meanwhile, and what the
   sentence depends on in the file system: the libraries it loaded, or
   failed to (see [intern] and [unloaded_named]). The tables of [Library]
   are first made to match the libraries of [st] (see [sync_libraries]);
   when they cannot be, the sentence fails with Library_changed. *)
let exec ?budget st vc =
  let libraries =
    Vernacstate.Synterp.unfreeze st.Vernacstate.synterp;
    match sync_libraries () with
    | () -> Ok ()
    | exception (Library_changed _ as e) -> Error (Exninfo.capture e)
  in
  collected := [];
  Flags.quiet := true;
  let run () = Vernacinterp.interp ~intern ~verbosely:true ~st vc in
  let r, loaded =
    recording_loads (fun () ->
        match refusal vc, libraries with
        | Some reason, _ -> Error (Exninfo.capture (Refused reason))
        | None, Error e -> Error e
        | None, Ok () -> guarded ?budget run)
  in
  (match r with Ok _ -> () | Error _ -> Vernacstate.Interp.invalidate_cache ());
  let msgs = List.rev !collected in
  collected := [];
  let deps = match r with Ok _ -> loaded | Error _ -> loaded @ unloaded_named vc loaded in
  r, msgs, deps

let error_message ((e, info) : Exninfo.iexn) =
  pp_to_string (CErrors.iprint (e, info))

(* ------------------------------------------------------------------------ *)
(* Proof state                                                              *)

let top_proof (st : Vernacstate.t) =
  Option.map Vernacstate.LemmaStack.get_top st.interp.lemmas

let proof_data st = Option.map (fun p -> Proof.data (Declare.Proof.get p)) (top_proof st)

(* True when no proof is open, or when the open one can be closed: what
   Qed checks (Declare.prepare_proof), that no goal is left, focused or
   not, and every "{" is closed, and also that no goal is shelved or given
   up (which Qed rejects and Admitted accepts). Qed may still
   fail on the universe and guard checks it does. *)
let proof_finished st =
  match top_proof st with
  | None -> true
  | Some p ->
    let p = Declare.Proof.get p in
    let d = Proof.data p in
    Proof.is_done p
    && (match Proof.unfocus_all p with
        | _ -> true
        | exception e when CErrors.noncritical e -> false)
    && List.for_all (fun e -> not (Evd.is_undefined d.sigma e)) (Evd.shelf d.sigma)
    && Evar.Set.is_empty (Evd.given_up d.sigma)

type hyp = { names : string list; ty : string; def : string option }
type goal = { hyps : hyp list; concl : string }

type goals = {
  focused : goal list;
  stack : (goal list * goal list) list;
  shelf : goal list;
  given_up : goal list;
}

let goal sigma g =
  let info = Evd.find_undefined sigma g in
  let env = Evd.evar_filtered_env (Global.env ()) info in
  let hyp (ids, body, ty) =
    { names = List.map Names.Id.to_string ids;
      ty = pp_to_string (Printer.pr_letype_env env sigma ty);
      def = Option.map (fun b -> pp_to_string (Printer.pr_leconstr_env ~inctx:true env sigma b)) body }
  in
  let hyps = Compat.named_hyps sigma env in
  { hyps = List.rev_map hyp hyps;
    concl =
      pp_to_string
        (Printer.pr_letype_env ~goal_concl_style:true env sigma (Evd.evar_concl info)) }

let goals st =
  match proof_data st with
  | None -> None
  | Some d ->
    Vernacstate.unfreeze_full_state st;
    let pr = List.map (goal d.sigma) in
    Some
      { focused = pr d.goals;
        stack = List.map (fun (l, r) -> (pr l, pr r)) d.stack;
        shelf = pr (Evd.shelf d.sigma);
        given_up = pr (Evar.Set.elements (Evd.given_up d.sigma)) }

(* ------------------------------------------------------------------------ *)
(* Recovery helpers (coq-lsp's rules for errors inside a document)          *)

let synthetic expr : V.vernac_control =
  CAst.make { V.control = []; attrs = []; expr = VernacSynPure expr }

let admitted = synthetic (VernacEndProof Admitted)

(* Give up every goal in focus of the open proof. *)
let give_up_focused (st : Vernacstate.t) =
  match st.interp.lemmas with
  | None -> st
  | Some stk ->
    Vernacstate.unfreeze_full_state st;
    let f =
      Declare.Proof.map ~f:(fun p ->
          let p, _, () = Proof.run_tactic (Global.env ()) Proofview.give_up p in
          p)
    in
    { st with interp = { st.interp with lemmas = Some (Vernacstate.LemmaStack.map_top stk ~f) } }

type recovery = Rerun_after_give_up | Admit | No_recovery

let recovery (vc : V.vernac_control) =
  match vc.v.expr with
  | VernacSynPure (VernacBullet _ | VernacEndSubproof) -> Rerun_after_give_up
  | VernacSynPure (VernacEndProof _) -> Admit
  | _ -> No_recovery
