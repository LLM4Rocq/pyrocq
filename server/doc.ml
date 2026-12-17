(* Documents: a file's text, split into sentences that are parsed and run
   lazily, in order, keeping the state after each one. A sentence that fails
   leaves the state unchanged, so checking carries on after it (as coq-lsp
   does). When a file's text changes, the sentences that end before the first
   changed byte keep their states and checking resumes after them. A
   sentence whose check is interrupted (the budget of the request ran out,
   see [interrupt]) is not recorded: it is checked again when next needed.
   A sentence that hits the memory limit fails like any other: its error is
   recorded and checking carries on after it.

   Each sentence also records the compiled library files (.vo, or .vos) it
   loaded or failed to load, with their stamps (see [Libraries.stamp]), and
   the libraries it needed that the load path did not resolve; so does the
   root (Prelude). A Require that failed also records the libraries it
   names that it did not get to load: their files, or their names when the
   load path does not resolve them (see [Rocq.exec]). When one of them changed
   on disk (or a missing library appeared), [refresh] checks the document
   again from the first sentence concerned (from the root, for the root's).
   States already handed out are unaffected.

   A request that needs only the statements before its target ([skip], see
   [skip_body]) lets the document skip proof bodies, as rocq c -vos does;
   the other requests check again, for real, the skipped proofs before
   their target. *)

module V = Vernacexpr

type sentence = {
  bp : int;                       (* byte offsets in the text, [bp, ep) *)
  ep : int;
  vc : V.vernac_control option;   (* None: syntax error *)
  after : Vernacstate.t;          (* state after; the state before on error *)
  error : (int * int * string) option;  (* its range [bp, ep), message *)
  feedback : (int * string) list;
  deps : Libraries.dep list;      (* the libraries it loaded, or failed to *)
  skipped : bool;                 (* not run: a skipped proof (see [skip_body]) *)
  in_section : bool;              (* skipped in a section, its body without
                                     Proof using: checked again at End *)
  mutable id : int option;        (* state id, once handed out *)
}

type t = {
  path : string;
  ws : Project.workspace;         (* the workspace the file belongs to *)
  root : Vernacstate.t;           (* the state before the first sentence *)
  root_deps : Libraries.dep list; (* the libraries the root loaded *)
  text : string;
  lines : int array;              (* byte offset of the start of each line *)
  sentences : sentence Dynarray.t;
  mutable pa : Procq.Parsable.t option;   (* None once the end is reached *)
  mutable last : Vernacstate.t;
  mutable root_id : int option;
  (* No proof that starts before this byte is skipped in a section without
     Proof using (see [skip_body]). *)
  mutable section_skips_from : int;
}

let line_starts text =
  let l = ref [ 0 ] in
  String.iteri (fun i c -> if c = '\n' then l := (i + 1) :: !l) text;
  Array.of_list (List.rev !l)

(* Index of the line holding byte [off], [lines] the starts of lines. *)
let line_of lines off =
  let rec go lo hi =
    if lo >= hi then lo
    else
      let mid = (lo + hi + 1) / 2 in
      if lines.(mid) <= off then go mid hi else go lo (mid - 1)
  in
  go 0 (Array.length lines - 1)

(* Positions: 0-based line, character counted in Unicode code points. *)
let is_cont c = Char.code c land 0xC0 = 0x80

(* The position of byte [off] of [text], whose lines start at [lines]. *)
let text_position text lines off =
  let off = max 0 (min off (String.length text)) in
  let line = line_of lines off in
  let chars = ref 0 in
  for i = lines.(line) to off - 1 do
    if not (is_cont text.[i]) then incr chars
  done;
  (line, !chars)

let position t = text_position t.text t.lines

(* The byte offset of a position. A character past the end of the line
   stops at the end of the line's content (before its newline): it never
   reaches the next line. *)
let offset t ~line ~character =
  let n = Array.length t.lines in
  if line < 0 then 0
  else if line >= n then String.length t.text
  else
    let stop = if line + 1 < n then t.lines.(line + 1) - 1 else String.length t.text in
    let rec go i k =
      if i >= stop || k = 0 then i
      else
        let j = ref (i + 1) in
        while !j < stop && is_cont t.text.[!j] do incr j done;
        go !j (k - 1)
    in
    go t.lines.(line) (max 0 character)

let source t = Loc.InFile { dirpath = None; file = t.path }

(* A parser for the text from byte [off] on, with absolute locations. *)
let parsable_at t off =
  let line = line_of t.lines off in
  let loc = Loc.create (source t) (line + 1) t.lines.(line) off off in
  let rest = String.sub t.text off (String.length t.text - off) in
  Procq.Parsable.make ~loc (Gramlib.Stream.of_string ~offset:off rest)

let make ?root ~ws ~path ~text () =
  let root, root_deps = match root with Some r -> r | None -> Project.document_root ws path in
  let t =
    { path; ws; root; root_deps; text; lines = line_starts text; sentences = Dynarray.create ();
      pa = None; last = root; root_id = None; section_skips_from = 0 } in
  t.pa <- Some (parsable_at t 0);
  t

(* Whether [vc] ends a proof whose body can be skipped (see [skip_body]).
   Not Proof term: when it fails, the proof stays open and the sentences
   after it continue it (a misspelt Proof using parses as one). *)
let ends_skippable_proof (vc : V.vernac_control) =
  (not (Vernacprop.has_query_control vc))
  &&
  match vc.v.expr with
  | VernacSynPure (VernacEndProof (Admitted | Proved (Opaque, None))) -> true
  | _ -> false

(* The last sentence of a skipped proof: its end, run as Admitted. *)
let skipped_end s = s.skipped && Stdlib.Option.fold ~none:false ~some:ends_skippable_proof s.vc

(* Truncate [t] before its [i]-th sentence, or before the skipped proof
   this would cut (checking it resumes after the sentence that opened it),
   and resume checking there. *)
let truncate t i =
  let rec start i =
    if i > 0 && (let s = Dynarray.get t.sentences (i - 1) in s.skipped && not (skipped_end s))
    then start (i - 1)
    else i
  in
  Dynarray.truncate t.sentences (start i);
  match Dynarray.find_last t.sentences with
  | Some s ->
    t.last <- s.after;
    t.pa <- Some (parsable_at t s.ep)
  | None ->
    t.last <- t.root;
    t.pa <- Some (parsable_at t 0)

(* The document for [text], reusing what [old] checked before the first
   byte where the two texts differ. *)
let update old ~text =
  let n = min (String.length old.text) (String.length text) in
  let rec diff i = if i < n && old.text.[i] = text.[i] then diff (i + 1) else i in
  let d = diff 0 in
  let t = make ~root:(old.root, old.root_deps) ~ws:old.ws ~path:old.path ~text () in
  let keep = ref true in
  Dynarray.iter
    (fun s ->
       (* The byte right after the sentence must be unchanged too: "x." can
          become "x.y". *)
       if !keep && s.ep < d then Dynarray.add_last t.sentences { s with id = s.id }
       else keep := false)
    old.sentences;
  truncate t (Dynarray.length t.sentences);
  t.root_id <- old.root_id;
  t.section_skips_from <- old.section_skips_from;
  t

(* The error [iexn] of the sentence [bp, ep): its range, the error's own
   location when it has one within the sentence, else the sentence's. *)
let error t ~bp ~ep ((_, info) as iexn) =
  let msg = Rocq.error_message iexn in
  match Loc.get_loc info with
  | Some l when l.Loc.fname = source t && bp <= l.bp && l.bp < l.ep && l.ep <= ep ->
    (l.bp, l.ep, msg)
  | _ -> (bp, ep, msg)

(* ------------------------------------------------------------------------ *)
(* Interrupted sentences                                                    *)

(* Checking a sentence was interrupted: the budget of the request ran out.
   The request fails with this error, and the range of the sentence being
   checked, as (line, character) positions, when there was one. *)
exception Interrupted of Exninfo.iexn * ((int * int) * (int * int)) option

(* Abandon the sentence [bp, ep) being checked: it is not recorded, and
   checking goes back to the end of the last recorded sentence, so the next
   request that needs it checks it again. *)
let interrupt ~sentence:(bp, ep) t iexn =
  truncate t (Dynarray.length t.sentences);
  raise (Interrupted (iexn, Some (position t bp, position t ep)))

(* The sentences checked since the last [reset_checked]: their byte ranges
   in the text of their document, and the time they took (seconds). A
   request checks one document. *)
let checked : (int * int * float) list ref = ref []

let reset_checked () = checked := []

(* [Rocq.exec] of the sentence [loc], interrupting it when it is. *)
let exec ?budget ~loc t st vc =
  let start = Unix.gettimeofday () in
  match Rocq.exec ?budget st vc with
  | Error iexn, _, _ when Rocq.interrupted iexn ->
    interrupt ~sentence:(loc.Loc.bp, loc.Loc.ep) t iexn
  | r ->
    checked := (loc.Loc.bp, loc.Loc.ep, Unix.gettimeofday () -. start) :: !checked;
    r

(* The state to carry on from when [vc] failed on [st], following coq-lsp:
   a failing bullet or "}" gives up the goals in focus and runs again; a
   failing proof end is replaced by Admitted. Otherwise, [st] itself. *)
let recover ?budget ~loc t st vc =
  let attempt st vc =
    match exec ?budget ~loc t st vc with Ok st', _, _ -> Some st' | Error _, _, _ -> None in
  let fallback = Stdlib.Option.value ~default:st in
  match Rocq.recovery vc with
  | Rocq.No_recovery -> st
  | Rocq.Rerun_after_give_up -> fallback (attempt (Rocq.give_up_focused st) vc)
  | Rocq.Admit -> fallback (attempt st Rocq.admitted)

(* ------------------------------------------------------------------------ *)
(* Skipped proofs                                                           *)

(* The body of a proof that ends with Qed (or Admitted)
   can be skipped, as rocq c -vos does: its sentences are parsed, not run,
   and the proof is closed by Admitted instead. This is done for the proof
   of a theorem statement (Lemma, Theorem, ..., one name) that is not
   universe polymorphic (such a lemma takes the universe constraints of its
   proof). A body sentence that is neither a proof step nor a query (it
   could change more than the proof: a definition, an option, a proof mode,
   ...), a nested proof, and any other proof end (Defined, Abort, Save)
   give up skipping: the proof is checked.

   In a section, the lemma is the same until the section ends, when it
   takes the section variables its proof used. A body that begins with
   Proof using says which: that sentence is run, and the rest skipped. A
   body without is skipped too, but the end of a section (End, of any
   segment) first checks again the proofs skipped this way (and none
   before that End is skipped this way again). *)

(* Whether the body of the proof that [t]'s last sentence leaves open can
   be skipped: that sentence is a theorem statement, or Proof using right
   after one; and whether it is skipped in a section without Proof using
   (None: it cannot be skipped). *)
let skippable_body t =
  let n = Dynarray.length t.sentences in
  let get i = Dynarray.get t.sentences i in
  let ok (s : sentence) = s.error = None && not s.skipped in
  (* The classifier reads the universe polymorphism flag of the current
     state. *)
  let statement s =
    ok s
    &&
    match s.vc with
    | Some ({ v = { expr = VernacSynPure (VernacStartTheoremProof _); _ }; _ } as vc) ->
      Vernacstate.unfreeze_full_state t.last;
      (match Vernac_classifier.classify_vernac vc with
       | VtStartProof (GuaranteesOpacity, [ _ ]) -> true
       | _ -> false
       | exception e when CErrors.noncritical e -> false)
    | _ -> false
  in
  let proof_using s =
    ok s
    && match s.vc with Some { v = { expr = VernacSynPure (VernacProof (_, Some _)); _ }; _ } -> true | _ -> false
  in
  if n >= 2 && proof_using (get (n - 1)) && statement (get (n - 2)) then Some false
  else if n >= 1 && statement (get (n - 1)) then
    (* [statement] left the state at [t.last]. *)
    if not (Lib.sections_are_opened ()) then Some false
    else if (get (n - 1)).bp >= t.section_skips_from then Some true
    else None
  else None

(* Skip the body of the open proof (see [skippable_body]), whose end must
   lie before byte [upto]: record its sentences as skipped, and its end as
   Admitted, run. False, and nothing changed, when it cannot be skipped. *)
let skip_body ?budget ~upto ~in_section t pa =
  let give_up () = truncate t (Dynarray.length t.sentences); false in
  let skipped ?(after = t.last) ?(feedback = []) ?(deps = []) (loc : Loc.t) vc =
    { bp = loc.bp; ep = loc.ep; vc = Some vc; after; error = None; feedback; deps;
      skipped = true; in_section; id = None }
  in
  let rec go body =
    match Rocq.parse t.last pa with
    | Rocq.End_of_input | Rocq.Syntax_error _ -> give_up ()
    | Rocq.Sentence (loc, _) when loc.Loc.ep > upto -> give_up ()
    | Rocq.Sentence (_, { v = { expr = VernacSynPure (VernacProof (_, Some _)); _ }; _ })
      when in_section && body = [] ->
      (* Run Proof using, then skip the rest (see [skippable_body]). *)
      give_up ()
    | Rocq.Sentence (loc, vc) when ends_skippable_proof vc ->
      (match exec ?budget ~loc t t.last Rocq.admitted with
       | Error _, _, _ -> give_up ()
       | Ok st, msgs, deps ->
         List.iter (fun (loc, vc) -> Dynarray.add_last t.sentences (skipped loc vc)) (List.rev body);
         let feedback = List.map (fun (l, pp) -> (Rocq.level_code l, Rocq.pp_to_string pp)) msgs in
         Dynarray.add_last t.sentences (skipped ~after:st ~feedback ~deps loc vc);
         t.last <- st;
         true)
    | Rocq.Sentence (loc, vc) ->
      (match Vernac_classifier.classify_vernac vc with
       | VtProofStep _ | VtQuery -> go ((loc, vc) :: body)
       | _ -> give_up ()
       | exception e when CErrors.noncritical e -> give_up ())
  in
  go []

(* Check again, for real, the skipped proofs that start before byte
   [upto] (every one by default). *)
let unskip ?(upto = max_int) t =
  let n = Dynarray.length t.sentences in
  let rec first i =
    if i >= n then None
    else
      let s = Dynarray.get t.sentences i in
      if s.bp > upto then None else if s.skipped then Some i else first (i + 1)
  in
  Stdlib.Option.iter (truncate t) (first 0)

(* [f] folded over the sentences of [t] up to [s] (included), in order. *)
let fold_upto f acc t s =
  let acc = ref acc and stop = ref false in
  Dynarray.iter
    (fun x ->
       if not !stop then begin
         acc := f !acc x;
         stop := x == s
       end)
    t.sentences;
  !acc

(* The number of proofs skipped before sentence [s] (included). *)
let skipped_proofs t s = fold_upto (fun n x -> if skipped_end x then n + 1 else n) 0 t s

(* ------------------------------------------------------------------------ *)
(* Checking                                                                 *)

(* Parse and run the next sentence, within [budget] when given; false at
   the end of the text. With [skip], the body of a proof that ends before
   byte [skip] is skipped when it can be (see [skip_body]). *)
let rec step ?budget ?skip t =
  match t.pa with
  | None -> false
  | Some _ when Stdlib.Option.fold ~none:false ~some:Rocq.exhausted budget ->
    raise (Interrupted (Rocq.timed_out (Stdlib.Option.get budget), None))
  | Some pa when skip <> None ->
    (match skippable_body t with
     | Some in_section ->
       Project.activate t.ws;
       if skip_body ?budget ~upto:(Stdlib.Option.get skip) ~in_section t pa then true
       else step_one ?budget t
     | None -> step_one ?budget t)
  | Some _ -> step_one ?budget t

and step_one ?budget t =
  match t.pa with
  | None -> false
  | Some pa ->
    Project.activate t.ws;
    let before = (Procq.Parsable.loc pa).Loc.ep in
    (match Rocq.parse t.last pa with
     | Rocq.End_of_input -> t.pa <- None
     | Rocq.Syntax_error (loc, iexn) ->
       Dynarray.add_last t.sentences
         { bp = loc.Loc.bp; ep = loc.Loc.ep; vc = None; after = t.last;
           error = Some (error t ~bp:loc.Loc.bp ~ep:loc.Loc.ep iexn); feedback = []; deps = [];
           skipped = false; in_section = false; id = None };
       (* No progress: give up on the rest rather than loop. *)
       if (Procq.Parsable.loc pa).Loc.ep <= before then t.pa <- None
     | Rocq.Sentence (loc, { CAst.v = { expr = VernacSynterp (VernacEndSegment _); _ }; _ })
       when Dynarray.exists (fun s -> s.in_section) t.sentences ->
       (* The end of a segment, maybe a section: the lemmas whose proofs
          were skipped in a section without Proof using must get the
          section variables their proofs use. Check those proofs. *)
       t.section_skips_from <- loc.Loc.ep;
       let rec first i = if (Dynarray.get t.sentences i).in_section then i else first (i + 1) in
       truncate t (first 0)
     | Rocq.Sentence (loc, vc) ->
       (* [parse] left the global state at [t.last]; after a success, it is
          the new state. *)
       let r, msgs, deps = exec ?budget ~loc t t.last vc in
       let feedback = List.map (fun (l, pp) -> (Rocq.level_code l, Rocq.pp_to_string pp)) msgs in
       let after, error =
         match r with
         | Ok st -> (st, None)
         | Error iexn ->
           (recover ?budget ~loc t t.last vc, Some (error t ~bp:loc.Loc.bp ~ep:loc.Loc.ep iexn))
       in
       t.last <- after;
       Dynarray.add_last t.sentences
         { bp = loc.Loc.bp; ep = loc.Loc.ep; vc = Some vc; after; error; feedback; deps;
           skipped = false; in_section = false; id = None });
    t.pa <> None

(* [t] checked again where a library it loaded changed on disk: [t]
   itself, truncated before the first sentence that loaded a changed file,
   or a new document when the root's libraries changed. A stat per loaded
   library file, a load path lookup per missing library. *)
let refresh t =
  let changed (d : Libraries.dep) =
    (match d with Missing _ | Absent _ -> Project.activate t.ws | File _ -> ());
    Libraries.changed d
  in
  if List.exists changed t.root_deps then make ~ws:t.ws ~path:t.path ~text:t.text ()
  else begin
    let n = Dynarray.length t.sentences in
    let rec first i =
      if i >= n then None
      else if List.exists changed (Dynarray.get t.sentences i).deps then Some i
      else first (i + 1)
    in
    Stdlib.Option.iter (truncate t) (first 0);
    t
  end

let run_all ?budget t = while step ?budget t do () done

(* Check [t] up to its end, or until its checked sentences hold
   [max_errors] errors. *)
let check ?budget ?max_errors t =
  unskip t;
  let errors = ref (Dynarray.fold_left (fun n s -> if s.error <> None then n + 1 else n) 0 t.sentences) in
  let enough () = match max_errors with Some k -> !errors >= k | None -> false in
  let continue = ref true in
  while !continue && not (enough ()) do
    let n = Dynarray.length t.sentences in
    continue := step ?budget t;
    for i = n to Dynarray.length t.sentences - 1 do
      if (Dynarray.get t.sentences i).error <> None then incr errors
    done
  done

(* The errors of the sentences checked so far: (bp, ep, message). *)
let errors t =
  Dynarray.fold_left
    (fun acc s -> match s.error with Some e -> e :: acc | None -> acc)
    [] t.sentences
  |> List.rev

(* The end of the last sentence checked (0 when none). *)
let checked_upto t = match Dynarray.find_last t.sentences with Some s -> s.ep | None -> 0

(* Whether checking reached the end of the text. *)
let complete t = t.pa = None

(* The sentence whose state is the state at byte [off]: the last one that
   starts at or before [off]. None: the root state. With [skip], the
   bodies of the proofs that end before [off] may be skipped (see
   [skip_body]); without, the skipped proofs before [off] are checked. *)
let rec sentence_at ?budget ?(skip = false) t off =
  if not skip then unskip ~upto:off t;
  let started_after () =
    match Dynarray.find_last t.sentences with Some s -> s.bp > off | None -> false in
  let skip = if skip then Some off else None in
  while (not (started_after ())) && step ?budget ?skip t do () done;
  let r = ref None in
  Dynarray.iteri (fun i s -> if s.bp <= off then r := Some i) t.sentences;
  match !r with
  | Some i
    when skip <> None
         && (let s = Dynarray.get t.sentences i in s.skipped && not (skipped_end s)) ->
    (* Within the body of a proof skipped by an earlier request: check that
       proof. (At or after its end, the state is that of its Admitted.) *)
    truncate t i;
    sentence_at ?budget ~skip:true t off
  | r -> Stdlib.Option.map (Dynarray.get t.sentences) r

(* The errors of the sentences up to [s] (included), in order:
   (bp, ep, message), [bp, ep) the error's range. *)
let errors_upto t s =
  List.rev (fold_upto (fun acc x -> match x.error with Some e -> e :: acc | None -> acc) [] t s)

let starts_proof_named name (vc : V.vernac_control) =
  match Vernac_classifier.classify_vernac vc with
  | Vernacextend.VtStartProof (_, ids) ->
    List.exists (fun id -> Names.Id.to_string id = name) ids
  | _ -> false
  | exception e when CErrors.noncritical e -> false

(* The first sentence that opens a proof of [name]. A qualified name
   ("M.foo") names the proof of foo declared in a module whose path ends
   with M (the library's name included, sections excluded: the path of the
   constant once declared). With [skip], the proofs before it may be
   skipped (see [skip_body]); without, the skipped proofs before it are
   checked. *)
let find_theorem ?budget ?(skip = false) t name =
  let qual, id =
    match Libnames.repr_qualid (Libnames.qualid_of_string name) with
    | qual, id -> (qual, Names.Id.to_string id)
    | exception e when CErrors.noncritical e -> (Names.DirPath.empty, name)
  in
  let declared_in_qual s =
    Names.DirPath.is_empty qual
    ||
    (* The module path at the sentence: the same before and after it. *)
    (Vernacstate.unfreeze_full_state s.after;
     let dir, _ = Libnames.repr_path (Lib.make_path_except_section (Names.Id.of_string id)) in
     Libnames.is_dirpath_suffix_of qual dir)
  in
  let matches s =
    match s.vc with Some vc -> starts_proof_named id vc && declared_in_qual s | None -> false in
  (* The first match among the sentences [i, j). *)
  let rec cached i j =
    if i >= j then None
    else
      let s = Dynarray.get t.sentences i in
      if matches s then Some s else cached (i + 1) j
  in
  (* The first match from the [i]-th sentence on, stepping on as needed. *)
  let rec find i =
    let n = Dynarray.length t.sentences in
    match cached i n with
    | Some s -> Some s
    | None ->
      if step ?budget ?skip:(if skip then Some max_int else None) t then
        (* [step] truncates the sentences when a section ends (see [step_one]). *)
        find (min n (Dynarray.length t.sentences))
      else None
  in
  if skip then find 0
  else
    (* The proofs before the match must be checked: look for it before the
       first skipped proof, else check the skipped proofs again before
       stepping on (not after). *)
    let first_skipped = Dynarray.find_index (fun s -> s.skipped) t.sentences in
    let k = Stdlib.Option.value first_skipped ~default:(Dynarray.length t.sentences) in
    match cached 0 k with
    | Some s -> Some s
    | None ->
      unskip t;
      find k

(* ------------------------------------------------------------------------ *)
(* Table of contents                                                        *)

type toc_element = {
  name : string;
  range : int * int;
  detail : string;
  children : toc_element list;    (* the constructors or fields of an inductive *)
}

let range_of_loc = function Some l -> (l.Loc.bp, l.Loc.ep) | None -> (0, 0)

let theorem_detail : Decls.theorem_kind -> string = function
  | Theorem -> "Theorem" | Lemma -> "Lemma" | Fact -> "Fact" | Remark -> "Remark"
  | Property -> "Property" | Proposition -> "Proposition" | Corollary -> "Corollary"

let definition_detail : Decls.definition_object_kind -> string = function
  | Definition -> "Definition" | Coercion -> "Coercion" | SubClass -> "SubClass"
  | CanonicalStructure -> "CanonicalStructure" | Example -> "Example"
  | Fixpoint -> "Fixpoint" | CoFixpoint -> "CoFixpoint" | Scheme -> "Scheme"
  | StructureComponent -> "StructureComponent" | IdentityCoercion -> "IdentityCoercion"
  | Instance -> "Instance" | Method -> "Method" | Let -> "Let" | LetContext -> "LetContext"

let assumption_detail (d : V.discharge) (k : Decls.assumption_object_kind) =
  match d, k with
  | DoDischarge, Definitional -> "Variable"
  | DoDischarge, Logical -> "Hypothesis"
  | NoDischarge, Definitional -> "Parameter"
  | NoDischarge, Logical -> "Axiom"
  | _, Conjectural -> "Conjecture"
  | _, Context -> "Context"

let inductive_detail : V.inductive_kind -> string = function
  | Inductive_kw -> "Inductive" | CoInductive -> "CoInductive" | Variant -> "Variant"
  | Record -> "Record" | Structure -> "Structure" | Class _ -> "Class"

let elem ?(children = []) ~range ~detail (lid : Names.lident) =
  { name = Names.Id.to_string lid.CAst.v; range; detail; children }

let lname_elem ~range ~detail (ln : Names.lname) =
  match ln.CAst.v with
  | Names.Name id -> [ { name = Names.Id.to_string id; range; detail; children = [] } ]
  | Names.Anonymous -> []

(* The declarations of a sentence, read from its syntax: a sentence that
   failed still declares its names (as in coq-lsp). *)
let toc_of_sentence s =
  match s.vc with
  | None -> []
  | Some vc ->
    let range = (s.bp, s.ep) in
    (match vc.v.expr with
     | VernacSynPure (VernacStartTheoremProof (k, l)) ->
       List.map (fun ((lid, _), _) -> elem ~range ~detail:(theorem_detail k) lid) l
     | VernacSynPure (VernacDefinition ((_, k), (ln, _), _)) ->
       lname_elem ~range ~detail:(definition_detail k) ln
     | VernacSynPure (VernacFixpoint (_, (_, l))) ->
       List.map (fun (r : V.recursive_expr_gen) -> elem ~range ~detail:"Fixpoint" r.fname) l
     | VernacSynPure (VernacCoFixpoint (_, l)) ->
       List.map (fun (r : V.recursive_expr_gen) -> elem ~range ~detail:"CoFixpoint" r.fname) l
     | VernacSynPure (VernacInstance ((ln, _), _, _, _, _)) ->
       lname_elem ~range ~detail:"Instance" ln
     | VernacSynPure (VernacAssumption ((d, k), _, l)) ->
       List.concat_map
         (fun (_, (ids, _)) ->
            List.map (fun (lid, _) ->
                elem ~range:(range_of_loc lid.CAst.loc) ~detail:(assumption_detail d k) lid) ids)
         l
     | VernacSynPure (VernacInductive (k, l)) ->
       List.map
         (fun ((((_, ((lid, _) : Constrexpr.cumul_ident_decl)), _, _, body) : V.inductive_expr), _) ->
            let children =
              match body with
              | V.Constructors cs ->
                List.map (fun (_, (c, _)) ->
                    elem ~range:(range_of_loc c.CAst.loc) ~detail:"Constructor" c) cs
              | V.RecordDecl (_, fields, _) ->
                List.concat_map
                  (fun ((f : V.local_decl_expr), _) ->
                     let ln = match f with AssumExpr (ln, _, _) | DefExpr (ln, _, _, _) -> ln in
                     lname_elem ~range:(range_of_loc ln.CAst.loc) ~detail:"Field" ln)
                  fields
            in
            elem ~children ~range ~detail:(inductive_detail k) lid)
         l
     | VernacSynterp (VernacNotation (infix, ntn)) ->
       let s' = ntn.ntn_decl_string in
       [ { name = s'.CAst.v; range; detail = (if infix then "Infix" else "Notation"); children = [] } ]
     | VernacSynPure e -> (
       match Compat.abbreviation_name e with
       | Some lid -> [ elem ~range ~detail:"Notation" lid ]
       | None -> [])
     | _ -> [])

(* The declarations of [t], in order. *)
let toc ?budget t =
  run_all ?budget t;
  List.concat_map toc_of_sentence (Dynarray.to_list t.sentences)
