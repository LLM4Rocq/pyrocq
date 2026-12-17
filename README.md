# Pyrocq

[![CI](https://img.shields.io/github/actions/workflow/status/LLM4Rocq/pyrocq/ci.yml?branch=main&style=for-the-badge&label=CI)](https://github.com/LLM4Rocq/pyrocq/actions/workflows/ci.yml)
[![Python 3.10+](https://img.shields.io/badge/python-3.10+-blue.svg?style=for-the-badge)](https://www.python.org/downloads/)
[![Rocq 9.0–9.3](https://img.shields.io/badge/rocq-9.0--9.3-blue.svg?style=for-the-badge)](https://rocq-prover.org/)
[![OCaml 5.3+](https://img.shields.io/badge/ocaml-5.3+-blue.svg?style=for-the-badge)](https://ocaml.org/)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg?style=for-the-badge)](https://github.com/llm4rocq/pyrocq/blob/main/LICENSE)

Pyrocq is a Python API for lightweight communication with the [Rocq](https://rocq-prover.org/) proof assistant via `pyrocq-server`, a light document manager built directly on the Rocq API.

## Overview

Pyrocq covers what [rocq-mcp](https://github.com/LLM4Rocq/rocq-mcp) needs from [Pytanque](https://github.com/LLM4Rocq/pytanque), without depending on [coq-lsp](https://github.com/ejgallego/coq-lsp).

### Key Features

- **Interactive theorem proving**: Execute tactics and commands step by step
- **Comprehensive feedback**: Access all Rocq messages (errors, warnings, search results)
- **State management**: Navigate proof states
- **Position-based queries**: Get states at specific file positions

## Installation

Requirements:
- **OCaml >= 5.3** (`pyrocq-server` uses `Dynarray` and `memprof-limits`). Older switches will not build it: create one with `opam switch create rocq ocaml-base-compiler.5.3.0`.
- **Rocq >= 9.0**, installed in the same opam switch.
- **Python >= 3.10** for the client.

First, install `pyrocq-server`. The easiest way is to use the [opam](https://opam.ocaml.org/) package manager to manage ocaml and rocq dependencies.

```bash
opam pin add pyrocq https://github.com/llm4rocq/pyrocq.git#0.1.1
```

You can then install pyrocq directly from github.

```bash
pip install git+https://github.com/llm4rocq/pyrocq.git
```

### Development Installation

We recommend using uv for the python part.
```bash
cd pyrocq
opam switch create . ocaml-base-compiler.5.3.0 --no-install
opam install . --deps-only --with-dev-setup
eval $(opam env)
dune build
dune install
uv sync
```

## Quick Start

Pyrocq starts `pyrocq-server` as a subprocess and communicates with it over stdio:

```python
from pyrocq import Pyrocq

with Pyrocq() as client:
    # Start a proof
    state = client.start("./examples/foo.v", "addnC")
    print(f"Initial state: {state.st}, finished: {state.proof_finished}")

    # Execute tactics step by step
    state = client.run(state, "induction n.")
    state = client.run(state, "auto.")

    # Check current goals
    goals = client.goals(state)
    print(f"Current goals: {len(goals)}")
```

You can quickly try this example with:

```bash
uv run python examples/foo.py
```

## API Overview

### Core Methods

- **`start(file, theorem)`**: Begin a proof session (*theorem* may be qualified by its enclosing modules, e.g. `"M.foo"`)
- **`run(state, command)`**: Execute tactics or commands
- **`goals(state)`**: Get current proof goals

### Advanced Features

- **`set_workspace(dir)`**: Use the load path of *dir*'s `_RocqProject`/`_CoqProject` (read again on every call); returns the warnings reading it gave (e.g. unknown arguments)
- **`get_root_state(file)`**: Get initial document state
- **`complete_goals(state)`**: Get all goals (focused, unfocused, shelved, given up)
- **`toc(file)`**: The declarations of a file, in order (name, keyword, range; constructors and fields as `children` of their inductive). Modules and sections are not listed, so a name declared in two modules appears twice
- **`get_state_at_pos(file, line, char, skip_proofs=False, timeout=None)`**: Get proof state at position
- **`check(file, max_errors=None, timeout=None)`**: Check a file up to its end, or up to its `max_errors`-th error; resumable (see Documents)
- **`stale_libraries(state)`**: The libraries a state loaded whose file changed on disk since
- **`assumptions(state, name)`**: What `Print Assumptions name` lists, structured (see below)
- **`release(states)`**: Free proof states

### Documents

The server checks a file's sentences lazily, in order, and keeps the state after each one. On every request it re-reads the file: after an edit, the sentences before the first changed character keep their states. It also tracks the compiled libraries (`.vo`, or `.vos`) each sentence loaded: when one of them changed on disk (e.g. a dependency was recompiled), the file is checked again from the first sentence that loaded it. Likewise, a `Require` that failed (library missing, or not loadable) is checked again once a library it needs (one it names, or a dependency of one) appears or its file changes. States already returned are never changed: a client holding one decides itself whether it is stale. One exception: Rocq reads the opaque proofs (`Qed`) of a library from its file when needed (e.g. by `Print`, `Print Assumptions`), so when a library was recompiled with different opaque proofs, and the server has since loaded the new file, commands on states that loaded the old file fail with `ROCQ_ERROR` ("... has changed on disk ...") instead of reading another file's proofs.

`check(file, max_errors=None, timeout=None)` checks a file in order up to its end, or until its checked sentences hold `max_errors` errors, and returns its `diagnostics`, whether it reached the end (`complete`) and where it stopped (`checked_upto`). Running out of `timeout` is not an error there: the result says so (`interrupted`, whose `range` is the sentence being checked) and the next request carries on from `checked_upto`. With an edit-and-check loop, each round checks the file again only from the first change.

States of a document carry `sentence`, the range of the sentence they come after, and the states of `start` and `get_state_at_pos` carry `checked`: how many sentences the request checked, how long that took, and the slowest ones.

With `skip_proofs=True`, `start` and `get_state_at_pos` may skip the bodies of the proofs before their target, as `rocq c -vos` does: the proof of a theorem statement (`Lemma`, `Theorem`, ..., not universe polymorphic) that ends with `Qed` or `Admitted` is parsed, not run, and closed by `Admitted`, when its body holds only proof steps and queries. In a section, the lemma is the same until the section ends, when it takes the section variables its proof uses: a body that begins with `Proof using` runs that sentence and skips the rest, and the proofs skipped without it are checked when the section ends (at its `End`). The state has the same statements, with those lemmas admitted (`state.skipped_proofs` counts them; a state `run` from it carries the count), and errors in the skipped bodies are not in its `diagnostics`. Without `skip_proofs`, `start` and `get_state_at_pos` check the skipped proofs before their target again; `check` checks all of them; `toc`, which reads only the syntax, may leave them skipped.

`stale_libraries(state)` lists the libraries the state loaded whose file changed on disk since (e.g. a dependency recompiled by `make` after the state was made): a client holding a state can tell whether a clean compile might disagree with it.

The server keeps at most `PYROCQ_MAX_DOCUMENTS` documents (default 64), dropping the least recently used one to make room for a new one, and drops a document whose file no longer exists. A dropped document is checked again when next requested; the states it handed out stay valid until released. Compiled libraries are loaded once per process and shared by every document.

### Timeouts

`start`, `run`, `get_state_at_pos`, `toc`, `check` and `assumptions` take an optional `timeout` (seconds): a budget for the whole request inside the server (unbounded by default). When it runs out, the request raises `RocqError` with code `TIMEOUT` (-32004) and the server stays usable (`check` returns instead, see Documents). A document sentence interrupted this way is not recorded: a later request checks it again. The error's `data.range` is the sentence being checked. The client waits `timeout + 5` seconds before giving up on its own (`CLIENT_TIMEOUT`).

A sentence may grow the server's heap by at most `PYROCQ_MEMORY_MB` (default 4096). One that goes over fails: in a document, like any other error (it shows in the `diagnostics` of later states and checking carries on after it); in `run`, the request raises `RocqError` with code `MEMORY_LIMIT` (-32007). The server stays usable.

```python
from pyrocq import TIMEOUT, RocqError

try:
    state = client.start("./examples/foo.v", "addnC", timeout=10)
except RocqError as e:
    if e.code == TIMEOUT:
        ...
```

### Working with Feedback

All commands return states with feedback containing Rocq messages:

```python
state = client.run(state, "Search nat.")
for level, message in state.feedback:
    print(f"Level {level}: {message}")
```

States of a document (from `start`, `get_state_at_pos`, `get_root_state`) also carry `diagnostics`: the errors of the document's sentences up to that state (the document carries on after an error, as coq-lsp does), each with its range (the failing term or tactic when Rocq locates the error, else the whole sentence) and message:

```python
state = client.get_state_at_pos("./examples/foo.v", 10, 0)
for d in state.diagnostics:
    print(f"{d.range.start.line}:{d.range.start.character}: {d.message}")
```

A `run` that fails with `ROCQ_ERROR` carries in `e.data.range` the part of the command Rocq blames (a range of the command's text), when that is not the whole sentence: e.g. the unknown name in `rewrite (foo x nonexistent).`. Otherwise `e.data` is `None`.

### Assumptions

`assumptions(state, name)` lists what `Print Assumptions name` prints on `state`: each assumption with its kernel name (its full path, whatever the state imports: a file's own `Axiom classic` is not `Stdlib.Logic.Classical_Prop.classic`), its kind, and the type of a variable or constant. Kinds: `variable` (a section variable), `axiom`, `parameter`, `context` (how the constant was declared), `admitted` (a lemma closed by `Admitted`, or a `Conjecture`), `primitive`, `symbol`, and the unsafe flags (`positivity`, `guard`, `type_in_type`, `uip`, ...: see `protocol.atd`). On a state from `skip_proofs`, the skipped lemmas are `admitted`: ask on a state without it.

```python
for a in client.assumptions(state, "my_theorem"):
    print(a.name, a.kind, a.ty)
```

## Testing

First install dev dependencies for testing:

```bash
uv sync --dev
```

You can launch all the tests with pytest:

```bash
uv run pytest -v .
```

**Note:** Tests require `pyrocq-server` to be built (`dune build`) or available in PATH.

## Development

### Protocol

We use [atdpy](https://atd.readthedocs.io/en/latest/atdpy.html) to automatically generate serializers/deserializers from protocol type definitions. The same type definitions generate the OCaml code of `pyrocq-server` with [atdgen](https://atd.readthedocs.io/en/latest/atdgen.html).

A method `m` of the protocol is a pair of types `m_params` and `m_response` in `protocol.atd`. From these pairs, `tools/gen_methods.ml` generates the server's dispatch (`Methods.handlers`, one typed function per method) and the client's `routes.py`.

To add a new method:

1. Add type definitions `m_params` and `m_response` in `protocol.atd`
2. Run `dune build`: it regenerates `protocol.py` and `routes.py`, and fails until `server/main.ml` provides the handler `m` with the right type
3. Add the method to `client.py`

## Troubleshooting

### Common Issues

**Subprocess Errors**
- Ensure `pyrocq-server` command is available in PATH: `which pyrocq-server`
- Or set `PYROCQ_SERVER` to the path of the binary
- Check that the `pyrocq-server` process can access your Rocq files

**File Path Issues**
- Use absolute paths or ensure working directory is correct
- Check file exists and has proper Rocq syntax
- Ensure workspace is set correctly with `client.set_workspace()`

**Installation Issues**
- Ensure `pyrocq-server` is built against the same Rocq version as the libraries you use
- Verify installation: `pyrocq-server --help`
