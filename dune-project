(lang dune 3.13)

(name pyrocq)

(generate_opam_files true)

(source
 (github LLM4Rocq/pyrocq))

(license Apache-2.0)

(authors "LLM4Rocq")

(maintainers "LLM4Rocq")

(package
 (name pyrocq)
 (synopsis "A light Rocq document manager driven over JSON-RPC")
 (description
  "pyrocq-server checks Rocq documents sentence by sentence, keeps the state after each sentence, and runs commands on those states. It is the backend of the pyrocq Python client.")
 (depends
  ; Dynarray needs OCaml >= 5.2, memprof-limits >= 5.3 (on OCaml 5).
  (ocaml
   (>= 5.3))
  (dune
   (>= 3.13))
  (rocq-runtime
   (>= 9.0))
  yojson
  atdgen
  (atdgen-runtime
   (>= 2.0))
  (atdpy :with-dev-setup)
  memprof-limits
  ocamlfind))
