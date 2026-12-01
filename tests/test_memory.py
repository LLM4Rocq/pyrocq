"""Memory use of the server: compiled libraries are loaded once per process
and shared by every document, and the documents it keeps are bounded."""

import os
import subprocess
from pathlib import Path

import pytest

from pyrocq import Pyrocq
from test_client import SERVER, dep_workspace, make_workspace, rocq_compiler

pytestmark = pytest.mark.skipif(SERVER is None, reason="pyrocq-server not built")


@rocq_compiler
def test_documents_share_libraries(tmp_path):
    ws, use, compile_dep = dep_workspace(tmp_path)
    other = ws / "Other.v"
    other.write_text("From W Require Import Dep.\nLemma u : v + 0 = 1.\nProof.\n")
    compile_dep(1)
    with Pyrocq(server=SERVER, workspace=str(ws)) as client:
        s = client.start(str(use), "t")
        o = client.start(str(other), "u")
        assert client.run(s, "reflexivity.").proof_finished
        assert client.run(o, "reflexivity.").proof_finished
        # A rebuilt library is read again, for every document requiring it.
        compile_dep(2)
        s2, o2 = client.start(str(use), "t"), client.start(str(other), "u")
        assert (s2.st, o2.st) != (s.st, o.st)
        for st in (s2, o2):
            assert "= 2" in client.run(st, "Eval compute in v.").feedback[0][1]
        # States handed out earlier still see the library they loaded.
        for st in (s, o):
            assert "= 1" in client.run(st, "Eval compute in v.").feedback[0][1]


@rocq_compiler
def test_same_library_name_in_two_workspaces(tmp_path):
    # Two workspaces map different files to the same library name.
    use_a = make_workspace(tmp_path / "a", "Same", 1)
    use_b = make_workspace(tmp_path / "b", "Same", 2)
    with Pyrocq(server=SERVER) as client:
        client.set_workspace(str(tmp_path / "a"))
        client.set_workspace(str(tmp_path / "b"))
        for use, value in [(use_a, 1), (use_b, 2), (use_a, 1), (use_b, 2)]:
            # A new document each time: the root and the Require run again.
            copy = use.with_name(f"Copy{value}.v")
            copy.write_text(use.read_text())
            s = client.get_state_at_pos(str(copy), 1, 0)
            out = client.run(s, "Eval compute in v.").feedback[0][1]
            assert f"= {value}" in out
            copy.unlink()
