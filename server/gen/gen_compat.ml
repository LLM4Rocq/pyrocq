(* Emits [compat.ml] for the rocq-runtime this is linked against: one
   interface over the parts of the Rocq API that changed between the
   supported versions, so the rest of the server is version-independent.

   Interface of the generated module:
   - [of_parser name f]: a grammar entry running [f kw strm] (which never fails)
   - [lstream_next kw strm]: the next token, None at the end of the stream
   - [peeked_loc strm]: the location of the token just peeked (not consumed)
   - [timeout secs f]: [Some (f ())], or None when [secs] elapsed
   - [named_hyps sigma env]: the hypotheses of [env], compacted as Rocq
     displays them: (names, body, type), most recent first
   - [abbreviation_name e]: the name an abbreviation ("Notation f := ...")
     declares, when [e] is one
   - [is_redirect flag]: whether a control flag is "Redirect"
   - [synterp_ref ~name v]: a reference in the summary of the syntactic
     stage (saved with every state), initially [v]: its getter and setter
   - [silenced_warnings]: warnings coq-lsp's petanque never reported, turned
     off in every document so clients see the same feedback across versions *)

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

  (* Control.timeout returns a result instead of an option. *)
  if since (9, 2) then
    print_string
      {|
let timeout secs f =
  match Control.timeout secs f () with Ok v -> Some v | Error _ -> None
|}
  else print_string {|
let timeout secs f = Control.timeout secs f ()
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
|}
