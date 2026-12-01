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
   States already handed out are unaffected. *)

module V = Vernacexpr

type sentence = {
  bp : int;                       (* byte offsets in the text, [bp, ep) *)
  ep : int;
  vc : V.vernac_control option;   (* None: syntax error *)
  after : Vernacstate.t;          (* state after; the state before on error *)
  error : (int * int * string) option;  (* its range [bp, ep), message *)
  feedback : (int * string) list;
  deps : Libraries.dep list;      (* the libraries it loaded, or failed to *)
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
}

let line_starts text =
  let l = ref [ 0 ] in
  String.iteri (fun i c -> if c = '\n' then l := (i + 1) :: !l) text;
  Array.of_list (List.rev !l)

(* Index of the line holding byte [off]. *)
let line_of t off =
  let rec go lo hi =
    if lo >= hi then lo
    else
      let mid = (lo + hi + 1) / 2 in
      if t.lines.(mid) <= off then go mid hi else go lo (mid - 1)
  in
  go 0 (Array.length t.lines - 1)

(* Positions: 0-based line, character counted in Unicode code points. *)
let is_cont c = Char.code c land 0xC0 = 0x80

let position t off =
  let off = max 0 (min off (String.length t.text)) in
  let line = line_of t off in
  let chars = ref 0 in
  for i = t.lines.(line) to off - 1 do
    if not (is_cont t.text.[i]) then incr chars
  done;
  (line, !chars)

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
  let line = line_of t off in
  let loc = Loc.create (source t) (line + 1) t.lines.(line) off off in
  let rest = String.sub t.text off (String.length t.text - off) in
  Procq.Parsable.make ~loc (Gramlib.Stream.of_string ~offset:off rest)

let make ?root ~ws ~path ~text () =
  let root, root_deps = match root with Some r -> r | None -> Project.document_root ws path in
  let t =
    { path; ws; root; root_deps; text; lines = line_starts text; sentences = Dynarray.create ();
      pa = None; last = root; root_id = None } in
  t.pa <- Some (parsable_at t 0);
  t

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
  (match Dynarray.find_last t.sentences with
   | Some s ->
     t.last <- s.after;
     t.pa <- Some (parsable_at t s.ep)
   | None -> ());
  t.root_id <- old.root_id;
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
   The request fails with this error. *)
exception Interrupted of Exninfo.iexn

(* Abandon the sentence being checked: it is not recorded, and the parser
   goes back to the end of the last recorded sentence, so the next request
   that needs it checks it again. Every interruption goes through here. *)
let interrupt t iexn =
  let ep = match Dynarray.find_last t.sentences with Some s -> s.ep | None -> 0 in
  t.pa <- Some (parsable_at t ep);
  raise (Interrupted iexn)

(* [Rocq.exec], interrupting the current sentence of [t] when it is. *)
let exec ?budget t st vc =
  match Rocq.exec ?budget st vc with
  | Error iexn, _, _ when Rocq.interrupted iexn -> interrupt t iexn
  | r -> r

(* The state to carry on from when [vc] failed on [st], following coq-lsp:
   a failing bullet or "}" gives up the goals in focus and runs again; a
   failing proof end is replaced by Admitted. Otherwise, [st] itself. *)
let recover ?budget t st vc =
  let attempt st vc = match exec ?budget t st vc with Ok st', _, _ -> Some st' | Error _, _, _ -> None in
  let fallback = Stdlib.Option.value ~default:st in
  match Rocq.recovery vc with
  | Rocq.No_recovery -> st
  | Rocq.Rerun_after_give_up -> fallback (attempt (Rocq.give_up_focused st) vc)
  | Rocq.Admit -> fallback (attempt st Rocq.admitted)

(* Parse and run the next sentence, within [budget] when given; false at
   the end of the text. *)
let step ?budget t =
  match t.pa with
  | None -> false
  | Some _ when Stdlib.Option.fold ~none:false ~some:Rocq.exhausted budget ->
    raise (Interrupted (Rocq.timed_out (Stdlib.Option.get budget)))
  | Some pa ->
    Project.activate t.ws;
    let before = (Procq.Parsable.loc pa).Loc.ep in
    (match Rocq.parse t.last pa with
     | Rocq.End_of_input -> t.pa <- None
     | Rocq.Syntax_error (loc, iexn) ->
       Dynarray.add_last t.sentences
         { bp = loc.Loc.bp; ep = loc.Loc.ep; vc = None; after = t.last;
           error = Some (error t ~bp:loc.Loc.bp ~ep:loc.Loc.ep iexn); feedback = []; deps = [];
           id = None };
       (* No progress: give up on the rest rather than loop. *)
       if (Procq.Parsable.loc pa).Loc.ep <= before then t.pa <- None
     | Rocq.Sentence (loc, vc) ->
       (* [parse] left the global state at [t.last]; after a success, it is
          the new state. *)
       let r, msgs, deps = exec ?budget t t.last vc in
       let feedback = List.map (fun (l, pp) -> (Rocq.level_code l, Rocq.pp_to_string pp)) msgs in
       let after, error =
         match r with
         | Ok st -> (st, None)
         | Error iexn ->
           (recover ?budget t t.last vc, Some (error t ~bp:loc.Loc.bp ~ep:loc.Loc.ep iexn))
       in
       t.last <- after;
       Dynarray.add_last t.sentences
         { bp = loc.Loc.bp; ep = loc.Loc.ep; vc = Some vc; after; error; feedback; deps; id = None });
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
    (match first 0 with
     | None -> ()
     | Some i ->
       Dynarray.truncate t.sentences i;
       (match Dynarray.find_last t.sentences with
        | Some s ->
          t.last <- s.after;
          t.pa <- Some (parsable_at t s.ep)
        | None ->
          t.last <- t.root;
          t.pa <- Some (parsable_at t 0)));
    t
  end

let run_all ?budget t = while step ?budget t do () done

(* The sentence whose state is the state at byte [off]: the last one that
   starts at or before [off]. None: the root state. *)
let sentence_at ?budget t off =
  let started_after () =
    match Dynarray.find_last t.sentences with Some s -> s.bp > off | None -> false in
  while (not (started_after ())) && step ?budget t do () done;
  let r = ref None in
  Dynarray.iter (fun s -> if s.bp <= off then r := Some s) t.sentences;
  !r

(* The errors of the sentences up to [s] (included), in order:
   (bp, ep, message), [bp, ep) the error's range. *)
let errors_upto t s =
  let r = ref [] and stop = ref false in
  Dynarray.iter
    (fun x ->
       if not !stop then begin
         Stdlib.Option.iter (fun e -> r := e :: !r) x.error;
         stop := x == s
       end)
    t.sentences;
  List.rev !r

let starts_proof_named name (vc : V.vernac_control) =
  match Vernac_classifier.classify_vernac vc with
  | Vernacextend.VtStartProof (_, ids) ->
    List.exists (fun id -> Names.Id.to_string id = name) ids
  | _ -> false
  | exception e when CErrors.noncritical e -> false

(* The first sentence that opens a proof of [name]. A qualified name
   ("M.foo") names the proof of foo declared in a module whose path ends
   with M (the library's name included, sections excluded: the path of the
   constant once declared). *)
let find_theorem ?budget t name =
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
  let found = ref None in
  let i = ref 0 in
  let continue = ref true in
  while !found = None && !continue do
    if !i < Dynarray.length t.sentences then begin
      let s = Dynarray.get t.sentences !i in
      if matches s then found := Some s;
      incr i
    end
    else continue := step ?budget t
  done;
  !found

(* ------------------------------------------------------------------------ *)
(* Table of contents                                                        *)

type toc_element = {
  name : string;
  name_range : int * int;
  range : int * int;
  detail : string;
  kind : int;                     (* LSP SymbolKind, as coq-lsp uses them *)
  children : toc_element list;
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

let elem ?(children = []) ~range ~detail ~kind (lid : Names.lident) =
  { name = Names.Id.to_string lid.CAst.v; name_range = range_of_loc lid.CAst.loc;
    range; detail; kind; children }

let lname_elem ~range ~detail ~kind (ln : Names.lname) =
  match ln.CAst.v with
  | Names.Name id -> [ elem ~range ~detail ~kind (CAst.make ?loc:ln.CAst.loc id) ]
  | Names.Anonymous -> []

(* LSP SymbolKind of an inductive declaration, as coq-lsp reports it. *)
let inductive_kind : V.inductive_kind -> int = function
  | Class _ -> 5
  | Record | Structure -> 23
  | Inductive_kw | CoInductive | Variant -> 10

(* The declarations of a sentence, read from its syntax: a sentence that
   failed still declares its names (as in coq-lsp). *)
let toc_of_sentence s =
  match s.vc with
  | None -> []
  | Some vc ->
    let range = (s.bp, s.ep) in
    (match vc.v.expr with
     | VernacSynPure (VernacStartTheoremProof (k, l)) ->
       List.map (fun ((lid, _), _) -> elem ~range ~detail:(theorem_detail k) ~kind:12 lid) l
     | VernacSynPure (VernacDefinition ((_, k), (ln, _), _)) ->
       lname_elem ~range ~detail:(definition_detail k) ~kind:12 ln
     | VernacSynPure (VernacFixpoint (_, (_, l))) ->
       List.map (fun (r : V.recursive_expr_gen) -> elem ~range ~detail:"Fixpoint" ~kind:12 r.fname) l
     | VernacSynPure (VernacCoFixpoint (_, l)) ->
       List.map (fun (r : V.recursive_expr_gen) -> elem ~range ~detail:"CoFixpoint" ~kind:12 r.fname) l
     | VernacSynPure (VernacInstance ((ln, _), _, _, _, _)) ->
       lname_elem ~range ~detail:"Instance" ~kind:6 ln
     | VernacSynPure (VernacAssumption ((d, k), _, l)) ->
       List.concat_map
         (fun (_, (ids, _)) ->
            List.map (fun (lid, _) -> elem ~range:(range_of_loc lid.CAst.loc)
                         ~detail:(assumption_detail d k) ~kind:13 lid) ids)
         l
     | VernacSynPure (VernacInductive (k, l)) ->
       List.map
         (fun ((((_, ((lid, _) : Constrexpr.cumul_ident_decl)), _, _, body) : V.inductive_expr), _) ->
            let children =
              match body with
              | V.Constructors cs ->
                List.map (fun (_, (c, _)) ->
                    elem ~range:(range_of_loc c.CAst.loc) ~detail:"Constructor" ~kind:22 c) cs
              | V.RecordDecl (_, fields, _) ->
                List.concat_map
                  (fun ((f : V.local_decl_expr), _) ->
                     let ln = match f with AssumExpr (ln, _, _) | DefExpr (ln, _, _, _) -> ln in
                     lname_elem ~range:(range_of_loc ln.CAst.loc) ~detail:"Field" ~kind:8 ln)
                  fields
            in
            elem ~children ~range ~detail:(inductive_detail k) ~kind:(inductive_kind k) lid)
         l
     | VernacSynterp (VernacNotation (infix, ntn)) ->
       let s' = ntn.ntn_decl_string in
       [ { name = s'.CAst.v; name_range = range_of_loc s'.CAst.loc; range;
           detail = (if infix then "Infix" else "Notation"); kind = 25; children = [] } ]
     | VernacSynPure e -> (
       match Compat.abbreviation_name e with
       | Some lid -> [ elem ~range ~detail:"Notation" ~kind:25 lid ]
       | None -> [])
     | _ -> [])

(* coq-lsp's shape: every name (constructors included) mapped to the
   elements that declare it, sorted by name. *)
let toc ?budget t =
  run_all ?budget t;
  let elems = Dynarray.fold_left (fun acc s -> List.rev_append (toc_of_sentence s) acc) [] t.sentences in
  let elems = List.rev elems in
  let tbl = Hashtbl.create 64 in
  let add name e =
    Hashtbl.replace tbl name (e :: Stdlib.Option.value (Hashtbl.find_opt tbl name) ~default:[]) in
  List.iter
    (fun e ->
       add e.name e;
       List.iter (fun c -> add c.name e) e.children)
    elems;
  Hashtbl.fold (fun k v acc -> (k, List.rev v) :: acc) tbl []
  |> List.sort (fun (a, _) (b, _) -> compare a b)
