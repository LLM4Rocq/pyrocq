(* Projects and workspaces: reading project files (_RocqProject,
   _CoqProject) safely in a child process, the workspace of a directory and
   the load path it makes active, library names, and the root state of a
   document. *)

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
  ignore (Rocq.init ());
  let opts, unknown = Rocq.parse_args args in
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
      (fun p -> if not (List.mem p !Rocq.base_load_paths) then Loadpath.remove_load_path p)
      (Rocq.physical_load_paths ());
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
(* Document roots                                                           *)

(* The state before the first sentence of [file] in workspace [ws]: Rocq's
   per-document initialisation (load path, kernel flags), then the library
   of [file] is started (options, Prelude). Also the files of the libraries
   this loaded (Prelude). *)
let document_root ws file =
  let base = Rocq.init () in
  Vernacstate.unfreeze_full_state base;
  (* Rocq's per-document initialisation, on the base state. *)
  active := None;
  activate ws;
  let (), deps =
    Libraries.recording_loads (fun () ->
        Coqinit.start_library ~intern:Libraries.intern ~top:(library_name ws file)
          (Coqargs.injection_commands ws.opts))
  in
  if Compat.silenced_warnings <> [] then
    CWarnings.set_flags
      (String.concat "," (CWarnings.get_flags () :: List.map (( ^ ) "-") Compat.silenced_warnings));
  (Vernacstate.freeze_full_state (), deps)
