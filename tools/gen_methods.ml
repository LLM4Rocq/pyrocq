(* Generates the method layer of the protocol from protocol.atd.

   ATD describes data types only; it has no notion of methods. The methods
   are the pairs of types <m>_params / <m>_response, in the order of the
   file. From them this program emits:

   - [gen_methods ocaml protocol.atd]: server/methods.ml, with a record
     [handlers] (one typed function per method) and [dispatch], which
     decodes the parameters and encodes the result of each method with
     the matching atdgen functions. The server only provides [handlers]:
     a missing method, or a handler of the wrong type, does not compile.

   - [gen_methods python protocol.atd]: python/pyrocq/routes.py, the
     [Method] enum and the [ROUTES] table tying each method to its atdpy
     classes.

   A <m>_params without <m>_response (or the converse) is an error. *)

let read_file f = In_channel.with_open_bin f In_channel.input_all

(* The text of [s] without its (possibly nested) comments. *)
let strip_comments s =
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let rec go i depth =
    if i >= n then ()
    else if i + 1 < n && s.[i] = '(' && s.[i + 1] = '*' then go (i + 2) (depth + 1)
    else if depth > 0 && i + 1 < n && s.[i] = '*' && s.[i + 1] = ')' then go (i + 2) (depth - 1)
    else begin
      if depth = 0 then Buffer.add_char b s.[i];
      go (i + 1) depth
    end
  in
  go 0 0;
  Buffer.contents b

(* The names of the declared types, in order. *)
let type_names text =
  let re = Str.regexp "^type[ \t]+\\([a-z_][a-z0-9_]*\\)" in
  let rec go pos acc =
    match Str.search_forward re text pos with
    | p -> go (p + 1) (Str.matched_group 1 text :: acc)
    | exception Not_found -> List.rev acc
  in
  go 0 []

let chop_suffix ~suffix s =
  if String.ends_with ~suffix s then
    Some (String.sub s 0 (String.length s - String.length suffix))
  else None

let methods file =
  let names = type_names (strip_comments (read_file file)) in
  let params = List.filter_map (chop_suffix ~suffix:"_params") names in
  let responses = List.filter_map (chop_suffix ~suffix:"_response") names in
  let missing what l other =
    List.iter
      (fun m ->
         if not (List.mem m other) then begin
           Printf.eprintf "%s: type %s_%s has no matching %s_%s\n" file m what m
             (if what = "params" then "response" else "params");
           exit 1
         end)
      l
  in
  missing "params" params responses;
  missing "response" responses params;
  params

let camel s =
  String.split_on_char '_' s |> List.map String.capitalize_ascii |> String.concat ""

let ocaml ms =
  print_string "(* Generated from protocol.atd by tools/gen_methods.ml. Do not edit. *)\n\n";
  print_string "(* One function per method of the protocol. *)\ntype handlers = {\n";
  List.iter
    (fun m -> Printf.printf "  %s : Protocol_t.%s_params -> Protocol_t.%s_response;\n" m m m)
    ms;
  print_string "}\n\n";
  Printf.printf "let names = [ %s ]\n\n"
    (String.concat "; " (List.map (Printf.sprintf "%S") ms));
  print_string
    {|exception Unknown_method of string
exception Invalid_params of string

let decode of_string params =
  try of_string params with
  | Atdgen_runtime.Oj_run.Error m | Yojson.Json_error m -> raise (Invalid_params m)

(* [dispatch h meth params]: the JSON text of the result of method [meth]
   on the JSON text [params]. *)
let dispatch h meth params =
  match meth with
|};
  List.iter
    (fun m ->
       Printf.printf
         "  | %S ->\n    Protocol_j.string_of_%s_response\n      (h.%s (decode Protocol_j.%s_params_of_string params))\n"
         m m m m)
    ms;
  print_string "  | m -> raise (Unknown_method m)\n"

let python ms =
  print_string
    {|"""The methods of pyrocq-server, with their parameter and response types.

Generated from protocol.atd by tools/gen_methods.ml. Do not edit.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, unique
from typing import Any, Generic, Type, TypeVar

from . import protocol as p


@unique
class Method(str, Enum):
|};
  List.iter (fun m -> Printf.printf "    %s = %S\n" (String.uppercase_ascii m) m) ms;
  print_string
    {|

P = TypeVar("P")
R = TypeVar("R")


@dataclass(frozen=True)
class Route(Generic[P, R]):
    method: Method
    params: Type[P]
    response: Type[R]


ROUTES: dict[Method, Route[Any, Any]] = {
    r.method: r
    for r in [
|};
  List.iter
    (fun m ->
       Printf.printf "        Route(Method.%s, p.%sParams, p.%sResponse),\n"
         (String.uppercase_ascii m) (camel m) (camel m))
    ms;
  print_string "    ]\n}\n"

let () =
  match Sys.argv with
  | [| _; "ocaml"; file |] -> ocaml (methods file)
  | [| _; "python"; file |] -> python (methods file)
  | _ ->
    prerr_endline "usage: gen_methods (ocaml|python) protocol.atd";
    exit 2
