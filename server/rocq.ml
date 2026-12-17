(* Thin layer over the rocq-runtime API: initialisation, parsing, guarded
   execution of one sentence against an explicit state, goal views and
   assumptions.
   Every function takes the state it works on explicitly; the global Rocq
   state is only a scratch area. Workspaces are in [Project], loaded
   libraries in [Libraries]. *)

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

(* Whether the alarm of the current budget fired. Before 9.2 a Rocq timeout
   nested in the sentence (the Timeout command or tactic) also escapes as
   Control.Timeout: without the alarm, it is an error of the sentence. *)
let budget_fired = ref false

(* [Some (f ())], or None when [secs] elapsed: like Rocq's Control.timeout,
   but recording that the alarm is ours. *)
let with_timeout secs f =
  let handler _ =
    budget_fired := true;
    raise Control.Timeout
  in
  Memprof_limits.Masking.with_resource
    ~acquire:(fun () ->
        let old = Sys.signal Sys.sigalrm (Sys.Signal_handle handler) in
        ignore (Unix.setitimer Unix.ITIMER_REAL { it_interval = 0.; it_value = secs });
        old)
    ()
    ~release:(fun old ->
        ignore (Unix.setitimer Unix.ITIMER_REAL { it_interval = 0.; it_value = 0. });
        Sys.set_signal Sys.sigalrm old)
    ~scope:(fun _ -> try Some (f ()) with Control.Timeout when !budget_fired -> None)

(* [f ()] under the memory limit and, when given, what is left of the
   budget (at least 50ms, so that a sentence always gets a chance). *)
let guarded ?budget f =
  Memprof_limits.set_global_memory_limit (heap_kib () + (memory_limit_mb * 1024));
  budget_fired := false;
  let timeout = Option.map (fun b -> Float.max 0.05 (b.deadline -. Unix.gettimeofday ())) budget in
  let task () =
    try Ok (f ()) with
    | Control.Timeout when !budget_fired -> raise Control.Timeout
    | e when not (Memprof_limits.is_interrupted ()) -> Error (Exninfo.capture e)
  in
  let timed () =
    match timeout with
    | None -> Some (task ())
    | Some t -> with_timeout t task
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
  match e with Timed_out _ -> true | Control.Timeout -> !budget_fired | _ -> false

(* True when [exec] failed because the sentence hit the memory limit. *)
let memory_exceeded ((e, _) : Exninfo.iexn) = match e with Memory_limit -> true | _ -> false


(* Run one sentence on [st], within [budget] when given. Returns the new
   state or the error, the messages Rocq printed meanwhile, and what the
   sentence depends on in the file system: the libraries it loaded, or
   failed to (see [Libraries.intern] and [Libraries.unloaded_named]). The
   tables of [Library] are first made to match the libraries of [st] (see
   [Libraries.sync_libraries]); when they cannot be, the sentence fails
   with Library_changed. *)
let exec ?budget st vc =
  let libraries =
    Vernacstate.Synterp.unfreeze st.Vernacstate.synterp;
    match Libraries.sync_libraries () with
    | () -> Ok ()
    | exception (Libraries.Library_changed _ as e) -> Error (Exninfo.capture e)
  in
  collected := [];
  Flags.quiet := true;
  let run () = Vernacinterp.interp ~intern:Libraries.intern ~verbosely:true ~st vc in
  let r, loaded =
    Libraries.recording_loads (fun () ->
        match refusal vc, libraries with
        | Some reason, _ -> Error (Exninfo.capture (Refused reason))
        | None, Error e -> Error e
        | None, Ok () -> guarded ?budget run)
  in
  (match r with Ok _ -> () | Error _ -> Vernacstate.Interp.invalidate_cache ());
  let msgs = List.rev !collected in
  collected := [];
  let deps = match r with Ok _ -> loaded | Error _ -> loaded @ Libraries.unloaded_named vc loaded in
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
(* Assumptions                                                              *)

(* The kernel name of [gr]: its full path, whatever is imported. *)
let kernel_name env (gr : Names.GlobRef.t) =
  let in_block m f =
    match Environ.lookup_mind m env with
    | mib -> Names.ModPath.to_string (Names.MutInd.modpath m) ^ "." ^ Names.Id.to_string (f mib)
    | exception Not_found -> Names.MutInd.to_string m
  in
  match gr with
  | VarRef id -> Names.Id.to_string id
  | ConstRef c -> Names.Constant.to_string c
  | IndRef (m, i) -> in_block m (fun mib -> mib.mind_packets.(i).mind_typename)
  | ConstructRef ((m, i), j) -> in_block m (fun mib -> mib.mind_packets.(i).mind_consnames.(j - 1))

(* How a constant without body was declared: Admitted declares an
   assumption, as Conjecture does. *)
let constant_kind env kn =
  match Compat.constant_kind env kn with
  | Decls.IsAssumption Logical -> "axiom"
  | IsAssumption Definitional -> "parameter"
  | IsAssumption Context -> "context"
  | IsAssumption Conjectural -> "admitted"
  | IsPrimitive -> "primitive"
  | IsSymbol -> "symbol"
  | IsDefinition _ | IsProof _ | (exception Not_found) -> "axiom"

(* What Print Assumptions [name] lists on [st], by default: (kernel name,
   kind, type) (see protocol.atd), within [budget] when given. *)
let assumptions ?budget st name =
  let r =
    guarded ?budget (fun () ->
        Vernacstate.unfreeze_full_state st;
        Libraries.sync_libraries ();
        let env = Global.env () in
        let sigma = Evd.from_env env in
        let gr = Smartlocate.global_with_alias (Libnames.qualid_of_string name) in
        let transparent = Conv_oracle.get_transp_state (Environ.oracle env) in
        let access = Library.indirect_accessor [@warning "-3"] in
        let pr t =
          try Some (pp_to_string (Printer.pr_ltype_env env sigma t))
          with e when CErrors.noncritical e -> None
        in
        let flag kind gr = Some (kernel_name env gr, kind, None) in
        let assumption (o : Printer.context_object) t =
          match o with
          | Variable id -> Some (Names.Id.to_string id, "variable", pr t)
          | Axiom (Constant kn, _) -> Some (Names.Constant.to_string kn, constant_kind env kn, pr t)
          | Axiom (Positive m, _) -> flag "positivity" (IndRef (m, 0))
          | Axiom (Guarded gr, _) -> flag "guard" gr
          | Axiom (TypeInType gr, _) -> flag "type_in_type" gr
          | Axiom (UIP m, _) -> flag "uip" (IndRef (m, 0))
          | o ->
            Option.map
              (fun (kind, gr, t) -> (kernel_name env gr, kind, Option.bind t pr))
              (Compat.more_assumptions env o t)
        in
        List.filter_map
          (fun (o, t) -> assumption o t)
          (Printer.ContextObjectMap.bindings (Compat.assumptions access transparent gr)))
  in
  (match r with Ok _ -> () | Error _ -> Vernacstate.Interp.invalidate_cache ());
  r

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
