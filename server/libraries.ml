(* The compiled libraries the server loads: the per-process cache of
   loaded libraries ([intern]), the dependencies each sentence records in
   the file system (library files and their stamps, libraries the load
   path did not resolve) and their change detection, and the machinery
   that keeps Rocq's process-wide tables of opaque proofs in line with the
   libraries of the state a command runs on. *)

module V = Vernacexpr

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

(* ------------------------------------------------------------------------ *)
(* Dependencies of a failed Require                                         *)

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

(* ------------------------------------------------------------------------ *)
(* Stale libraries of a state                                               *)

(* The libraries the state [st] loaded whose file changed on disk since (a
   stat per library): their names and files. *)
let stale (st : Vernacstate.t) =
  Vernacstate.Synterp.unfreeze st.synterp;
  Dirpath_map.fold
    (fun dp o acc ->
       if stamp o.file <> o.stamp then (Names.DirPath.to_string dp, o.file) :: acc else acc)
    (loaded_from ()) []
  |> List.rev
