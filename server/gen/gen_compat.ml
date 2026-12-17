(* Emits [compat.ml] for the rocq-runtime this is linked against: one
   interface over the parts of the Rocq API that changed between the
   supported versions, so the rest of the server is version-independent.

   Interface of the generated module:
   - [of_parser name f]: a grammar entry running [f kw strm] (which never fails)
   - [lstream_next kw strm]: the next token, None at the end of the stream
   - [peeked_loc strm]: the location of the token just peeked (not consumed)
   - [named_hyps sigma env]: the hypotheses of [env], compacted as Rocq
     displays them: (names, body, type), most recent first
   - [abbreviation_name e]: the name an abbreviation ("Notation f := ...")
     declares, when [e] is one
   - [is_redirect flag]: whether a control flag is "Redirect"
   - [synterp_ref ~name v]: a reference in the summary of the syntactic
     stage (saved with every state), initially [v]: its getter and setter
   - [silenced_warnings]: warnings coq-lsp's petanque never reported, turned
     off in every document so clients see the same feedback across versions
   - [assumptions access st gr]: what Print Assumptions [gr] collects (the
     map Printer.pr_assumptionset prints)
   - [constant_kind env kn]: how the constant [kn] was declared (Not_found
     when not recorded)
   - [more_assumptions env o t]: for an object [o] of that map (of type [t])
     of a kind not every version has, its kind, reference and type (when
     printed); None for others, and for those Print Assumptions does not
     print by default *)

let major, minor =
  try Scanf.sscanf Coq_config.version "%d.%d" (fun a b -> (a, b))
  with _ -> (max_int, 0) (* unparsable (a dev build): assume the newest *)

let since v = (major, minor) >= v

let () =
  Printf.printf "(* Generated for rocq-runtime %s by gen/gen_compat.ml. *)\n\n"
    Coq_config.version;

  (* Custom grammar entries return a result, and LStream.next an option. *)
  if since (9, 2) then
    print_string
      {|let of_parser name f =
  Procq.Entry.of_parser name { parser_fun = (fun kw strm -> Ok (f kw strm)) }

let lstream_next kw strm = Gramlib.LStream.next kw strm
|}
  else
    print_string
      {|let of_parser name f = Procq.Entry.of_parser name { parser_fun = f }

let lstream_next kw strm =
  try Some (Gramlib.LStream.next kw strm) with Gramlib.Stream.Failure -> None
|};

  (* Stream locations became relative to the head of the stream (Rocq
     master, after 9.3): get_loc (count strm) is get_relative_loc 0. *)
  if since (9, 4) then
    print_string {|
let peeked_loc strm = Gramlib.LStream.get_relative_loc 0 strm
|}
  else
    print_string {|
let peeked_loc strm = Gramlib.LStream.get_loc (Gramlib.LStream.count strm) strm
|};

  (* Compacted hypotheses moved from Termops/Context to Ppconstr. *)
  if since (9, 3) then
    print_string
      {|
let named_hyps sigma env =
  List.map
    (fun d ->
       let ids, body, ty = Ppconstr.CompactedDecl.to_tuple d in
       (List.map (fun id -> id.Context.binder_name) ids, body, ty))
    (Ppconstr.compact_named_context sigma (Environ.named_context_val env))
|}
  else
    print_string
      {|
let named_hyps sigma env =
  List.map
    (function
      | Context.Compacted.Declaration.LocalAssum (ids, ty) ->
        (List.map (fun id -> id.Context.binder_name) ids, None, ty)
      | Context.Compacted.Declaration.LocalDef (ids, b, ty) ->
        (List.map (fun id -> id.Context.binder_name) ids, Some b, ty))
    (Termops.compact_named_context sigma (EConstr.named_context env))
|};

  (* VernacSyntacticDefinition became VernacAbbreviation, with a location. *)
  if since (9, 2) then
    print_string
      {|
let abbreviation_name : Vernacexpr.synpure_vernac_expr -> Names.lident option = function
  | VernacAbbreviation (lid, _, _, _) -> Some lid
  | _ -> None
|}
  else
    print_string
      {|
let abbreviation_name : Vernacexpr.synpure_vernac_expr -> Names.lident option = function
  | VernacSyntacticDefinition (lid, _, _) -> Some lid
  | _ -> None
|};

  (* Control flags gained a location. *)
  if since (9, 2) then
    print_string
      {|
let is_redirect (f : Vernacexpr.control_flag) =
  match f.CAst.v with ControlRedirect _ -> true | _ -> false
|}
  else
    print_string
      {|
let is_redirect (f : Vernacexpr.control_flag) =
  match f with ControlRedirect _ -> true | _ -> false
|};

  (* Summary.ref returns an abstract Summary.Ref.t (Rocq master). *)
  if since (9, 4) then
    print_string
      {|
let synterp_ref ~name v =
  let r = Summary.ref ~stage:Summary.Stage.Synterp ~name v in
  ((fun () -> Summary.Ref.get r), Summary.Ref.set r)
|}
  else
    print_string
      {|
let synterp_ref ~name v =
  let r = Summary.ref ~stage:Summary.Stage.Synterp ~name v in
  ((fun () -> !r), ( := ) r)
|};

  (* 9.3 warns when a proof does not start with "Proof." -- every proof run
     from a state returned by [start]. *)
  if since (9, 3) then print_string {|
let silenced_warnings = [ "missing-proof-command" ]
|}
  else print_string {|
let silenced_warnings = []
|};

  (* Print Assumptions takes several references (9.2), and also reports the
     theory's unsafe flags (9.3). *)
  if since (9, 3) then
    print_string {|
let assumptions access st gr = snd (Assumptions.assumptions access st [ gr ])
|}
  else if since (9, 2) then
    print_string {|
let assumptions access st gr = Assumptions.assumptions access st [ gr ]
|}
  else
    print_string
      {|
let assumptions access st gr =
  let c, _ = UnivGen.fresh_global_instance (Global.env ()) gr in
  Assumptions.assumptions access st gr c
|};

  (* The kinds of constants take an environment (9.3), and moved to Decls
     (Rocq master). *)
  if since (9, 4) then print_string {|
let constant_kind env kn = Decls.constant_kind env kn
|}
  else if since (9, 3) then print_string {|
let constant_kind env kn = Dumpglob.constant_kind env kn
|}
  else print_string {|
let constant_kind _ kn = Dumpglob.constant_kind kn
|};

  (* Unsafe flags added by 9.3 and Rocq master. *)
  if since (9, 4) then
    print_string
      {|
let more_assumptions env (o : Printer.context_object) t =
  match o with
  | Axiom (IndicesNotMattering m, _) when Environ.indices_matter env ->
    Some ("indices_not_mattering", Names.GlobRef.IndRef (m, 0), None)
  | Axiom (UncheckedEliminations gr, _) -> Some ("unchecked_eliminations", gr, None)
  | Axiom (ImpredicativeSet gr, _) when Environ.is_impredicative_set env ->
    Some ("impredicative_set", gr, None)
  | Axiom (UncheckedOpaque kn, _) -> Some ("unchecked_opaque", Names.GlobRef.ConstRef kn, None)
  | UnreachableOpaque kn -> Some ("unreachable_opaque", Names.GlobRef.ConstRef kn, Some t)
  | _ -> None
|}
  else if since (9, 3) then
    print_string
      {|
let more_assumptions env (o : Printer.context_object) _ =
  match o with
  | Axiom (IndicesNotMattering m, _) when Environ.indices_matter env ->
    Some ("indices_not_mattering", Names.GlobRef.IndRef (m, 0), None)
  | _ -> None
|}
  else print_string {|
let more_assumptions _ (_ : Printer.context_object) _ = None
|}
