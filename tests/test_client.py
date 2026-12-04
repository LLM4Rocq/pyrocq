"""End-to-end tests: the Python client against a real pyrocq-server.

The expected values were recorded from coq-lsp's ``pet`` on the same file,
so they also pin compatibility with the behaviour rocq-mcp relies on.
"""

import os
import re
import shutil
import subprocess
import time
from pathlib import Path

import pytest

from pyrocq import (
    INVALID_PARAMS,
    MEMORY_LIMIT,
    ROCQ_ERROR,
    SERVER_DIED,
    THEOREM_NOT_FOUND,
    TIMEOUT,
    UNKNOWN_STATE,
    Pyrocq,
    RocqError,
    State,
)

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "tests" / "data"
BASIC = DATA / "basic.v"


def _server() -> str | None:
    exe = os.environ.get("PYROCQ_SERVER")
    if exe:
        return exe
    built = ROOT / "_build" / "default" / "server" / "main.exe"
    if built.exists():
        return str(built)
    return shutil.which("pyrocq-server")


SERVER = _server()
pytestmark = pytest.mark.skipif(SERVER is None, reason="pyrocq-server not built")


@pytest.fixture(scope="module")
def rocq():
    with Pyrocq(server=SERVER, workspace=str(DATA)) as client:
        yield client


def goal_types(client, state):
    g = client.complete_goals(state)
    return None if g is None else [x.ty for x in g.goals]


def test_server_has_own_process_group(connected_client):
    pid = connected_client.process.pid
    assert os.getpgid(pid) == pid
    assert os.getpgid(pid) != os.getpgrp()


def test_root_state(rocq):
    root = rocq.get_root_state(str(BASIC))
    assert root.proof_finished
    assert rocq.complete_goals(root) is None


def test_start_and_goals(rocq):
    s = rocq.start(str(BASIC), "l1")
    assert not s.proof_finished
    g = rocq.complete_goals(s)
    assert [x.ty for x in g.goals] == ["a + 0 = a"]
    assert [(h.names, h.ty) for h in g.goals[0].hyps] == [(["a"], "nat")]
    assert g.stack == [] and g.shelf == [] and g.given_up == []


def test_run_feedback_and_finish(rocq):
    s = rocq.start(str(BASIC), "l1")
    s2 = rocq.run(s, "Proof. intros. Check a. rewrite Nat.add_0_r.")
    assert s2.feedback == [(3, "a\n     : nat")]
    assert goal_types(rocq, s2) == ["a = a"]
    s3 = rocq.run(s2, "reflexivity.")
    assert s3.proof_finished
    assert goal_types(rocq, s3) == []


def test_states_are_immutable(rocq):
    s = rocq.start(str(BASIC), "l1")
    rocq.run(s, "rewrite Nat.add_0_r.")
    assert goal_types(rocq, s) == ["a + 0 = a"]


def test_run_error(rocq):
    s = rocq.start(str(BASIC), "l1")
    with pytest.raises(RocqError) as e:
        rocq.run(s, "foo_bar.")
    assert e.value.code == ROCQ_ERROR
    assert "foo_bar" in e.value.message


def test_syntax_error(rocq):
    s = rocq.start(str(BASIC), "l1")
    with pytest.raises(RocqError) as e:
        rocq.run(s, "rewrite (.")
    assert e.value.code == ROCQ_ERROR


def test_theorem_not_found(rocq):
    with pytest.raises(RocqError) as e:
        rocq.start(str(BASIC), "nope")
    assert e.value.code == THEOREM_NOT_FOUND


def test_unknown_state(rocq):
    with pytest.raises(RocqError) as e:
        rocq.complete_goals(
            State(st=10**9, proof_finished=False, generation=rocq.generation)
        )
    assert e.value.code == UNKNOWN_STATE


def test_timeout(rocq):
    s = rocq.start(str(BASIC), "l1")
    with pytest.raises(RocqError) as e:
        rocq.run(s, "let rec f n := f (S n) in f 0.", timeout=1)
    assert e.value.code == TIMEOUT
    assert e.value.message.startswith("Timeout")
    # The server is still usable afterwards.
    assert goal_types(rocq, rocq.run(s, "rewrite Nat.add_0_r.")) == ["a = a"]


# (line, character) -> goals at that position, as pet reports them.
POSITIONS = [
    ((6, 0), (["a + 0 = a"], 0)),  # on "Lemma": after the statement
    ((7, 0), (["a + 0 = a"], 0)),  # on "Proof."
    ((8, 0), (["a + 0 = a"], 0)),  # blank before "rewrite": after Proof.
    ((8, 7), (["a = a"], 0)),  # inside "rewrite ...": after it
    ((9, 0), (None, None)),  # on "Qed.": proof closed
    ((12, 0), (["n + 0 = n /\\ 0 + n = n"], 0)),
    ((14, 2), (["n + 0 = n", "0 + n = n"], 0)),
    ((15, 4), (["n + 0 = n"], 1)),  # failing tactic: state before it
    ((16, 4), ([], 1)),  # failed bullet: goal given up, rerun
    ((17, 0), (None, None)),  # failed Qed: replaced by Admitted
    ((30, 0), (None, None)),  # past the end
]


@pytest.mark.parametrize("pos,expected", POSITIONS)
def test_state_at_pos(rocq, pos, expected):
    s = rocq.get_state_at_pos(str(BASIC), *pos)
    g = rocq.complete_goals(s)
    got = (None, None) if g is None else ([x.ty for x in g.goals], len(g.stack))
    assert got == expected


def test_state_at_pos_is_stable(rocq):
    a = rocq.get_state_at_pos(str(BASIC), 8, 7)
    b = rocq.get_state_at_pos(str(BASIC), 8, 7)
    assert a.st == b.st


def test_toc(rocq):
    toc = dict(rocq.toc(str(BASIC)))
    assert set(toc) == {"A", "B", "a", "c", "f", "l1", "t2", "x +++ y"}
    (l1,) = toc["l1"]
    assert l1.detail == "Lemma"
    assert (l1.range.start.line, l1.range.start.character) == (6, 0)
    assert (l1.range.end.line, l1.range.end.character) == (6, 21)
    assert (l1.name.range.start.character, l1.name.range.end.character) == (6, 8)
    (t2,) = toc["t2"]
    assert t2.detail == "Theorem"
    (a,) = toc["a"]
    assert a.detail == "Variable"
    (c,) = toc["c"]
    assert c.detail == "Inductive"
    assert [ch.name.v for ch in c.children] == ["A", "B"]
    assert toc["A"] == toc["c"]
    (ntn,) = toc["x +++ y"]
    assert ntn.detail == "Notation"
    (f,) = toc["f"]
    assert f.detail == "Definition"


def test_edit_reuses_prefix(rocq, tmp_path):
    src = BASIC.read_text()
    p = tmp_path / "edit.v"
    p.write_text(src)
    before = rocq.get_state_at_pos(str(p), 8, 7)
    # Change the second theorem only: the first proof's states are kept.
    p.write_text(src.replace("bad_tac.", "rewrite Nat.add_0_r."))
    after = rocq.get_state_at_pos(str(p), 8, 7)
    assert after.st == before.st
    s = rocq.get_state_at_pos(str(p), 15, 4)
    assert goal_types(rocq, s) == ["n = n"]
    # Changing the first proof invalidates its states.
    p.write_text(src.replace("rewrite Nat.add_0_r.", "rewrite <- plus_n_O."))
    changed = rocq.get_state_at_pos(str(p), 8, 7)
    assert changed.st != before.st
    assert goal_types(rocq, changed) == ["a = a"]


def make_workspace(root: Path, logical: str, value: int) -> Path:
    """A workspace mapping theories/ to *logical*, with a compiled Lib.v
    defining ``v := value``, and a file Use.v that requires it."""
    theories = root / "theories"
    theories.mkdir(parents=True)
    (root / "_RocqProject").write_text(f"-Q theories {logical}\n")
    (theories / "Lib.v").write_text(f"Definition v := {value}.\n")
    subprocess.run(
        ["rocq", "c", "-Q", str(theories), logical, str(theories / "Lib.v")],
        check=True,
        capture_output=True,
    )
    (theories / "Use.v").write_text(
        f"From {logical} Require Import Lib.\n"
        "Lemma value_is : v = v.\n"
        "Proof.\n"
        "  reflexivity.\n"
        "Qed.\n"
    )
    return theories / "Use.v"


rocq_compiler = pytest.mark.skipif(shutil.which("rocq") is None, reason="needs rocq")


@rocq_compiler
def test_workspaces_side_by_side(tmp_path):
    use_a = make_workspace(tmp_path / "a", "WsA", 1)
    use_b = make_workspace(tmp_path / "b", "WsB", 2)
    with Pyrocq(server=SERVER) as client:
        client.set_workspace(str(tmp_path / "a"))
        sa = client.start(str(use_a), "value_is")
        client.set_workspace(str(tmp_path / "b"))
        sb = client.start(str(use_b), "value_is")
        # Switching workspace does not restart the server: states survive,
        # and commands on them see their own workspace's libraries.
        a = client.run(sa, "Eval compute in v.")
        b = client.run(sb, "Eval compute in v.")
        assert "= 1" in a.feedback[0][1]
        assert "= 2" in b.feedback[0][1]
        # Each workspace sees only its own load path.
        with pytest.raises(RocqError) as e:
            client.run(sa, "From WsB Require Import Lib.")
        assert e.value.code == ROCQ_ERROR


@rocq_compiler
def test_file_belongs_to_enclosing_workspace(tmp_path):
    use_a = make_workspace(tmp_path / "a", "WsA", 1)
    use_b = make_workspace(tmp_path / "b", "WsB", 2)
    with Pyrocq(server=SERVER) as client:
        client.set_workspace(str(tmp_path / "a"))
        client.set_workspace(str(tmp_path / "b"))
        # The current workspace is b, but Use.v of a is inside workspace a.
        s = client.start(str(use_a), "value_is")
        assert "= 1" in client.run(s, "Eval compute in v.").feedback[0][1]


@rocq_compiler
def test_library_name_from_load_path(tmp_path):
    use_a = make_workspace(tmp_path / "a", "WsA", 1)
    with Pyrocq(server=SERVER, workspace=str(tmp_path / "a")) as client:
        s = client.get_state_at_pos(str(use_a), 4, 0)  # after Qed
        s = client.run(s, "Locate value_is.")
        assert "WsA.Use.value_is" in s.feedback[0][1]


def dep_workspace(tmp_path):
    """A workspace mapping its directory to W, with Use.v requiring W.Dep
    (not compiled), and a function compiling Dep.v with ``v := value``."""
    ws = tmp_path / "ws"
    ws.mkdir()
    (ws / "_RocqProject").write_text("-Q . W\n")
    dep, use = ws / "Dep.v", ws / "Use.v"

    def compile_dep(value):
        dep.write_text(f"Definition v := {value}.\n")
        subprocess.run(
            ["rocq", "c", "-Q", str(ws), "W", str(dep)],
            check=True,
            capture_output=True,
        )

    use.write_text(
        "Definition before := 0.\n"
        "From W Require Import Dep.\n"
        "Lemma t : v = 1.\n"
        "Proof.\n"
    )
    return ws, use, compile_dep


@rocq_compiler
def test_recompiled_library_is_reloaded(tmp_path):
    ws, use, compile_dep = dep_workspace(tmp_path)
    compile_dep(1)
    with Pyrocq(server=SERVER, workspace=str(ws)) as client:
        s = client.start(str(use), "t")
        first = client.get_state_at_pos(str(use), 0, 0)
        client.run(s, "reflexivity.")
        # Nothing changed: the document is not checked again.
        assert client.start(str(use), "t").st == s.st
        compile_dep(2)
        s2 = client.start(str(use), "t")
        assert s2.st != s.st
        assert "= 2" in client.run(s2, "Eval compute in v.").feedback[0][1]
        with pytest.raises(RocqError):
            client.run(s2, "reflexivity.")
        # Sentences before the Require keep their states.
        assert client.get_state_at_pos(str(use), 0, 0).st == first.st
        # States handed out earlier are unaffected.
        assert "= 1" in client.run(s, "Eval compute in v.").feedback[0][1]


def opaque_library(ws: Path, value: int, extra: bool = False) -> None:
    """Compile L.X in *ws*: v := value, and an opaque proof p : v = v
    (after another opaque proof q when *extra*)."""
    ws.mkdir(parents=True, exist_ok=True)
    (ws / "_RocqProject").write_text("-Q . L\n")
    q = "Lemma q : 7 = 7. Proof. exact (eq_refl 7). Qed.\n" if extra else ""
    (ws / "X.v").write_text(
        f"Definition v := {value}.\n{q}"
        f"Lemma p : v = v. Proof. exact (eq_refl {value}). Qed.\n"
    )
    subprocess.run(
        ["rocq", "c", "-Q", str(ws), "L", str(ws / "X.v")],
        check=True,
        capture_output=True,
    )


def printed_p(client, state):
    out = client.run(state, "Set Printing All. Print p.").feedback
    return [m for _, m in out if m.startswith("p =")]


def proof_of(value):
    return [f"p = @eq_refl nat {'(S ' * value}O{')' * value}\n     : @eq nat v v"]


@rocq_compiler
def test_opaque_proofs_of_same_library_name_in_two_workspaces(tmp_path):
    # L.X is a different file in each workspace, with its opaque proof p at
    # a different place in the file's table of opaque proofs.
    a, b = tmp_path / "a", tmp_path / "b"
    opaque_library(a, 1)
    opaque_library(b, 2, extra=True)
    (a / "a.v").write_text(
        "Require Import L.X.\nDefinition k := 0.\nSet Printing All.\nPrint p.\n"
    )
    (b / "b.v").write_text("Require Import L.X.\n")
    with Pyrocq(server=SERVER) as client:
        client.set_workspace(str(a))
        client.set_workspace(str(b))
        sa = client.get_state_at_pos(str(a / "a.v"), 0, 0)
        sb = client.get_state_at_pos(str(b / "b.v"), 0, 0)
        for _ in range(2):
            assert printed_p(client, sa) == proof_of(1)
            assert printed_p(client, sb) == proof_of(2)
        # The rest of a.v, checked after b.v loaded its L.X.
        sb = client.get_state_at_pos(str(b / "b.v"), 0, 0)
        assert printed_p(client, sb) == proof_of(2)
        s = client.get_state_at_pos(str(a / "a.v"), 3, 0)
        assert [m for _, m in s.feedback if m.startswith("p =")] == proof_of(1)
        out = client.run(sa, "Print Assumptions p.").feedback
        assert out[-1][1] == "Closed under the global context"


@rocq_compiler
def test_opaque_proofs_of_a_rebuilt_library(tmp_path):
    ws = tmp_path / "ws"
    opaque_library(ws, 1)
    use = ws / "use.v"
    use.write_text("Require Import L.X.\n")
    with Pyrocq(server=SERVER, workspace=str(ws)) as client:
        old = client.get_state_at_pos(str(use), 0, 0)
        assert printed_p(client, old) == proof_of(1)
        # Rebuilt with another opaque proof before p.
        opaque_library(ws, 2, extra=True)
        new = client.get_state_at_pos(str(use), 0, 0)
        assert new.st != old.st
        assert printed_p(client, new) == proof_of(2)
        # The old state's proofs are gone from disk: commands on it are
        # refused rather than answered from the new file.
        for _ in range(2):
            with pytest.raises(RocqError) as e:
                printed_p(client, old)
            assert e.value.code == ROCQ_ERROR
            assert "has changed on disk" in e.value.message
            assert printed_p(client, new) == proof_of(2)


@rocq_compiler
def test_failed_require_is_retried_once_the_library_exists(tmp_path):
    ws, use, compile_dep = dep_workspace(tmp_path)
    with Pyrocq(server=SERVER, workspace=str(ws)) as client:
        # Dep.vo does not exist: the Require fails, and so does the lemma.
        with pytest.raises(RocqError):
            client.start(str(use), "t")
        (d,) = client.get_state_at_pos(str(use), 1, 0).diagnostics
        assert "Dep" in d.message
        # Still missing: the document is not checked again.
        assert (
            client.get_state_at_pos(str(use), 1, 0).st
            == client.get_state_at_pos(str(use), 1, 0).st
        )
        compile_dep(1)
        s = client.start(str(use), "t")
        assert s.diagnostics == []
        client.run(s, "reflexivity.")


@rocq_compiler
def test_failed_require_is_retried_once_the_library_is_replaced(tmp_path):
    ws, use, compile_dep = dep_workspace(tmp_path)
    compile_dep(1)
    good = (ws / "Dep.vo").read_bytes()
    (ws / "Dep.vo").write_bytes(b"not a compiled library\n")
    with Pyrocq(server=SERVER, workspace=str(ws)) as client:
        with pytest.raises(RocqError):
            client.start(str(use), "t")
        (ws / "Dep.vo").write_bytes(good)
        s = client.start(str(use), "t")
        assert s.diagnostics == []
        client.run(s, "reflexivity.")


# -- Regressions found by running rocq-mcp on pyrocq -------------------------


def test_toc_lists_failed_declarations_and_fields(tmp_path):
    p = tmp_path / "rec.v"
    p.write_text(
        "Class Foo := { foo_field : nat }.\n"
        "Instance bad_inst : Foo := { foo_field := true }.\n"
        "Record R := mkR { fa : nat; fb : bool }.\n"
    )
    with Pyrocq(server=SERVER, workspace=str(tmp_path)) as client:
        toc = dict(client.toc(str(p)))
    # As pet: failed declarations are listed, and fields point to their record.
    assert set(toc) == {"Foo", "foo_field", "bad_inst", "R", "fa", "fb"}
    (r,) = toc["R"]
    assert (r.detail, r.kind) == ("Record", 23)
    assert [(c.name.v, c.detail, c.kind) for c in r.children] == [
        ("fa", "Field", 8),
        ("fb", "Field", 8),
    ]
    assert toc["fa"] == toc["R"]
    assert (toc["Foo"][0].detail, toc["Foo"][0].kind) == ("Class", 5)
    assert (toc["bad_inst"][0].detail, toc["bad_inst"][0].kind) == ("Instance", 6)


def test_feedback_matches_pet(rocq):
    root = rocq.get_root_state(str(BASIC))
    assert rocq.run(root, "Definition foo := 1.").feedback == [(4, "foo is defined")]
    # No plugin-loading chatter.
    assert rocq.run(root, "From Stdlib Require Import Lia.").feedback == []
    # No "proof not started by Proof" warning on states returned by start.
    s = rocq.start(str(BASIC), "l1")
    s = rocq.run(s, "rewrite Nat.add_0_r.")
    assert s.feedback == []
    assert rocq.run(s, "reflexivity. Qed.").feedback == [(4, "l1 is defined")]


def test_dead_server_is_not_restarted_implicitly():
    client = Pyrocq(server=SERVER, workspace=str(DATA))
    client.connect()
    s = client.start(str(BASIC), "l1")
    client.process.kill()
    client.process.wait()
    with pytest.raises(RocqError) as e:
        client.goals(s)
    assert e.value.code == SERVER_DIED
    assert client.process.poll() is not None  # still dead
    client.connect()
    with pytest.raises(RocqError) as e:
        client.goals(s)  # a state of the dead server
    assert e.value.code == UNKNOWN_STATE
    assert client.goals(client.start(str(BASIC), "l1"))
    client.close()


def test_server_version():
    out = subprocess.run([SERVER, "--version"], capture_output=True, text=True)
    assert out.returncode == 0
    assert out.stdout.startswith("pyrocq-server ")
    assert "(Rocq " in out.stdout


# -- Regressions found by the audit ------------------------------------------


def test_released_document_states_are_registered_again(rocq, tmp_path):
    p = tmp_path / "release.v"
    p.write_text(BASIC.read_text())
    s = rocq.start(str(p), "l1")
    root = rocq.get_root_state(str(p))
    at = rocq.get_state_at_pos(str(p), 8, 7)
    rocq.release([s, root, at])
    s2 = rocq.start(str(p), "l1")
    assert s2.st != s.st
    assert goal_types(rocq, s2) == ["a + 0 = a"]
    root2 = rocq.get_root_state(str(p))
    assert root2.st != root.st
    assert rocq.complete_goals(root2) is None
    at2 = rocq.get_state_at_pos(str(p), 8, 7)
    assert goal_types(rocq, at2) == ["a = a"]


def test_column_past_end_of_line_stays_on_the_line(rocq):
    # Line 8 is "  rewrite Nat.add_0_r. reflexivity.", line 9 "Qed.".
    s = rocq.get_state_at_pos(str(BASIC), 8, 100)
    assert goal_types(rocq, s) == []  # after reflexivity, proof still open
    # Line 9 is "Qed.", line 10 "End S.": still inside the section.
    s = rocq.get_state_at_pos(str(BASIC), 9, 100)
    assert rocq.complete_goals(s) is None
    rocq.run(s, "Check a.")


@rocq_compiler
def test_set_workspace_rereads_the_project_file(tmp_path):
    lib = tmp_path / "Lib.v"
    lib.write_text("Definition v := 1.\n")
    project = tmp_path / "_RocqProject"

    def compile_as(logical):
        project.write_text(f"-Q . {logical}\n")
        subprocess.run(
            ["rocq", "c", "-Q", str(tmp_path), logical, str(lib)],
            check=True,
            capture_output=True,
        )

    use = tmp_path / "Use.v"
    use.write_text("From B Require Import Lib.\nLemma u : v = 1.\nProof.\n")
    compile_as("A")
    with Pyrocq(server=SERVER) as client:
        client.set_workspace(str(tmp_path))
        with pytest.raises(RocqError):
            client.run(client.get_root_state(str(use)), "From B Require Import Lib.")
        compile_as("B")
        client.set_workspace(str(tmp_path))
        s = client.start(str(use), "u")
        assert goal_types(client, s) == ["v = 1"]


LOOP = (
    "Lemma before : True.\n"
    "Proof. exact I. Qed.\n"
    "Lemma loop : True.\n"
    "Proof.\n"
    "  let rec f n := f (S n) in f 0.\n"
    "Admitted.\n"
    "Lemma later : 1 = 1.\n"
    "Proof. reflexivity. Qed.\n"
)


def test_document_check_budget(rocq, tmp_path):
    p = tmp_path / "loop.v"
    p.write_text(LOOP)
    for _ in range(2):  # the looping sentence is not recorded: tried again
        t0 = time.monotonic()
        with pytest.raises(RocqError) as e:
            rocq.start(str(p), "later", timeout=1)
        assert time.monotonic() - t0 < 4
        assert e.value.code == TIMEOUT
        assert e.value.message.startswith("Timeout")
    # The server answers other requests, and what was checked is kept.
    assert goal_types(rocq, rocq.start(str(p), "loop", timeout=1)) == ["True"]
    for call in (
        lambda: rocq.get_state_at_pos(str(p), 7, 0, timeout=0.5),
        lambda: rocq.toc(str(p), timeout=0.5),
    ):
        with pytest.raises(RocqError) as e:
            call()
        assert e.value.code == TIMEOUT
    # Once the loop is edited away, the same request succeeds.
    p.write_text(LOOP.replace("let rec f n := f (S n) in f 0.", "exact I."))
    assert goal_types(rocq, rocq.start(str(p), "later", timeout=1)) == ["1 = 1"]


BIG = "Definition big := Eval cbv in Nat.pow 2 24.\n"
AFTER_BIG = "Lemma after : True. Proof. exact I. Qed.\n"


def test_memory_limit(tmp_path, monkeypatch):
    monkeypatch.setenv("PYROCQ_MEMORY_MB", "100")
    p = tmp_path / "big.v"
    p.write_text(BIG + AFTER_BIG)
    with Pyrocq(server=SERVER) as client:
        # In a document, the sentence fails like any other: checking
        # carries on after it, every time.
        for _ in range(2):
            s = client.start(str(p), "after", timeout=60)
            (d,) = s.diagnostics
            assert d.range.start.line == 0
            assert "Memory limit exceeded" in d.message
            assert "PYROCQ_MEMORY_MB" in d.message
        assert [name for name, _ in client.toc(str(p), timeout=60)] == [
            "after",
            "big",
        ]
        # In run, the request fails with its own code.
        root = client.get_root_state(str(p))
        with pytest.raises(RocqError) as e:
            client.run(root, BIG, timeout=60)
        assert e.value.code == MEMORY_LIMIT
        assert "Memory limit exceeded" in e.value.message
        # The server is still usable.
        assert client.run(root, "Check 1.").feedback
        assert goal_types(client, client.start(str(BASIC), "l1")) == ["a + 0 = a"]


@pytest.mark.parametrize("tactic", ["shelve", "admit"])
def test_proof_not_finished_with_shelved_or_given_up_goals(rocq, tactic):
    root = rocq.get_root_state(str(BASIC))
    s = rocq.run(root, "Goal True /\\ True.")
    s = rocq.run(s, f"split. {tactic}. exact I.")
    assert goal_types(rocq, s) == []
    assert not s.proof_finished
    done = rocq.run(root, "Goal True /\\ True. split. exact I. exact I.")
    assert done.proof_finished


def test_document_states_report_earlier_errors(rocq):
    assert rocq.get_root_state(str(BASIC)).diagnostics == []
    assert rocq.start(str(BASIC), "l1").diagnostics == []
    assert rocq.get_state_at_pos(str(BASIC), 14, 2).diagnostics == []
    # After t2's Qed: bad_tac (line 15), the bullet that follows it, Qed.
    s = rocq.get_state_at_pos(str(BASIC), 17, 0)
    lines = [(d.range.start.line, d.range.start.character) for d in s.diagnostics]
    assert lines == [(15, 4), (16, 2), (17, 0)]
    assert "bad_tac" in s.diagnostics[0].message
    # The range of the error itself: "bad_tac", without the ".".
    assert (s.diagnostics[0].range.end.line, s.diagnostics[0].range.end.character) == (
        15,
        11,
    )
    # States of run report none.
    assert rocq.run(s, "Check 1.").diagnostics == []


def test_start_reports_earlier_errors(rocq, tmp_path):
    p = tmp_path / "errs.v"
    p.write_text("Definition x := undefined_thing.\nLemma k : True.\n")
    (d,) = rocq.start(str(p), "k").diagnostics
    assert (d.range.start.line, d.range.end.line) == (0, 0)
    assert "undefined_thing" in d.message


def test_states_of_another_client_are_refused():
    with Pyrocq(server=SERVER, workspace=str(DATA)) as a:
        with Pyrocq(server=SERVER, workspace=str(DATA)) as b:
            assert a.generation != b.generation
            s = a.start(str(BASIC), "l1")
            with pytest.raises(RocqError) as e:
                b.goals(s)
            assert e.value.code == UNKNOWN_STATE


@pytest.mark.parametrize("project", ["-Q\n", "-arg -w\n"])
def test_malformed_project_file(tmp_path, project):
    (tmp_path / "_RocqProject").write_text(project)
    with Pyrocq(server=SERVER) as client:
        with pytest.raises(RocqError) as e:
            client.set_workspace(str(tmp_path))
        assert e.value.code == INVALID_PARAMS
        assert "_RocqProject" in e.value.message
        # The server is still there.
        assert client.start(str(BASIC), "l1")


def test_project_warnings_are_reported(tmp_path):
    (tmp_path / "_RocqProject").write_text("-Q . A\n-arg -no-such-option\n")
    with Pyrocq(server=SERVER) as client:
        (w,) = client.set_workspace(str(tmp_path))
        assert "-no-such-option" in w
        assert client.initialize().warnings == [w]
        assert client.set_workspace(str(DATA)) == []


@pytest.mark.parametrize(
    "cmd,reason",
    [('Cd "/".', "working directory"), ('Redirect "out" Check 1.', "write a file")],
)
def test_process_commands_are_refused(rocq, tmp_path, cmd, reason):
    root = rocq.get_root_state(str(BASIC))
    with pytest.raises(RocqError) as e:
        rocq.run(root, cmd)
    assert e.value.code == ROCQ_ERROR
    assert "pyrocq refuses this command" in e.value.message
    assert reason in e.value.message
    assert rocq.run(root, "Check 1.")
    # Refused in documents too.
    p = tmp_path / "refused.v"
    p.write_text(f"{cmd}\nLemma k : True.\n")
    (d,) = rocq.start(str(p), "k").diagnostics
    assert reason in d.message


@rocq_compiler
def test_package_load_path_survives_workspace_switches(tmp_path, monkeypatch):
    # A findlib package providing the Rocq library MyPkg.Lib.
    pkg = tmp_path / "findlib" / "mypkg"
    (pkg / "rocq.d").mkdir(parents=True)
    (pkg / "META").write_text('version = "1"\nrocqpath = "MyPkg"\n')
    (pkg / "rocq.d" / "Lib.v").write_text("Definition w := 7.\n")
    subprocess.run(
        ["rocq", "c", "-Q", str(pkg / "rocq.d"), "MyPkg", "Lib.v"],
        cwd=pkg / "rocq.d",
        check=True,
        capture_output=True,
    )
    path = os.environ.get("OCAMLPATH")
    paths = [str(tmp_path / "findlib")] + ([path] if path else [])
    monkeypatch.setenv("OCAMLPATH", os.pathsep.join(paths))
    ws = tmp_path / "ws"
    ws.mkdir()
    (ws / "_RocqProject").write_text("-arg -package -arg mypkg\n")
    use = ws / "Use.v"
    use.write_text("From MyPkg Require Import Lib.\nLemma u : w = 7.\nProof.\n")
    with Pyrocq(server=SERVER) as client:
        version = client.initialize().rocq_version
        if tuple(map(int, re.findall(r"\d+", version)[:2])) < (9, 3):
            pytest.skip("-package needs Rocq 9.3")
        assert client.set_workspace(str(ws)) == []
        s = client.start(str(use), "u")
        assert s.diagnostics == []
        # Switching to another workspace and back keeps the package's path.
        client.set_workspace(str(DATA))
        client.start(str(BASIC), "l1")
        assert client.run(s, "Eval compute in w.").feedback[0][1].startswith("     = 7")
        client.run(client.get_root_state(str(use)), "From MyPkg Require Import Lib.")


@pytest.mark.parametrize(
    "project", ["-R . Foo\n-impredicative-set\n", "-docroot a\n-docroot b\n"]
)
def test_project_file_rocq_rejects(tmp_path, project):
    # Rocq's reader of project files exits the process on these.
    (tmp_path / "_CoqProject").write_text(project)
    with Pyrocq(server=SERVER) as client:
        with pytest.raises(RocqError) as e:
            client.set_workspace(str(tmp_path))
        assert e.value.code == INVALID_PARAMS
        assert "_CoqProject" in e.value.message
        assert client.start(str(BASIC), "l1")
    # At startup (--workspace), the server stays up too: requests that
    # need the workspace fail, others are answered.
    with Pyrocq(server=SERVER, workspace=str(tmp_path)) as client:
        for _ in range(2):
            with pytest.raises(RocqError) as e:
                client.start(str(BASIC), "l1")
            assert e.value.code == INVALID_PARAMS
        client.set_workspace(str(DATA))
        assert client.start(str(BASIC), "l1")


def test_large_project_file(tmp_path):
    # The arguments read from this file are larger than a pipe holds.
    long = "d" * 100
    lines = "".join(f"-Q {tmp_path}/{long}{i} Lib{i}\n" for i in range(1000))
    (tmp_path / "_CoqProject").write_text(lines)
    with Pyrocq(server=SERVER) as client:
        t = time.monotonic()
        client.query("set_workspace", {"dir": str(tmp_path)}, timeout=20)
        assert time.monotonic() - t < 10
        assert client.start(str(BASIC), "l1")
        # Still an error when invalid, and the server stays usable.
        (tmp_path / "_CoqProject").write_text(lines + "-Q\n")
        with pytest.raises(RocqError) as e:
            client.query("set_workspace", {"dir": str(tmp_path)}, timeout=20)
        assert e.value.code == INVALID_PARAMS
        assert "_CoqProject" in e.value.message
        assert client.start(str(BASIC), "l1")


MODULES = (
    "Module A.\n"
    "Lemma foo : True.\n"
    "Proof. exact I. Qed.\n"
    "End A.\n"
    "Module B.\n"
    "Lemma foo : 1 = 1.\n"
    "Proof. reflexivity. Qed.\n"
    "Module C.\n"
    "Lemma foo : 2 = 2.\n"
    "Proof. reflexivity. Qed.\n"
    "End C.\n"
    "End B.\n"
)


@pytest.mark.parametrize(
    "name,goal",
    [
        ("foo", "True"),
        ("A.foo", "True"),
        ("B.foo", "1 = 1"),
        ("C.foo", "2 = 2"),
        ("B.C.foo", "2 = 2"),
        ("mods.B.foo", "1 = 1"),
    ],
)
def test_start_qualified_name(rocq, tmp_path, name, goal):
    p = tmp_path / "mods.v"
    p.write_text(MODULES)
    assert goal_types(rocq, rocq.start(str(p), name)) == [goal]


@pytest.mark.parametrize("name", ["D.foo", "A.C.foo", "C.B.foo", "B.bar"])
def test_start_wrong_qualifier(rocq, tmp_path, name):
    p = tmp_path / "mods.v"
    p.write_text(MODULES)
    with pytest.raises(RocqError) as e:
        rocq.start(str(p), name)
    assert e.value.code == THEOREM_NOT_FOUND


def test_proof_not_finished_inside_an_open_brace(rocq):
    root = rocq.get_root_state(str(BASIC))
    s = rocq.run(root, "Goal True. { exact I.")
    assert goal_types(rocq, s) == []
    assert not s.proof_finished  # Qed would fail: "}" is missing
    assert rocq.run(s, "}").proof_finished
    s = rocq.run(root, "Goal True /\\ True. split. - exact I.")
    assert not s.proof_finished
    assert rocq.run(s, "- exact I.").proof_finished


def test_state_hash_is_wide(rocq):
    s = rocq.start(str(BASIC), "l1")
    same = rocq.run(rocq.get_root_state(str(BASIC)), "Lemma l1 (a : nat) : a + 0 = a.")
    other = rocq.run(s, "rewrite Nat.add_0_r.")
    h, h_same, h_other = (rocq.state_hash(x) for x in (s, same, other))
    assert h == h_same
    assert h != h_other
    # 62 bits of MD5, not OCaml's 30-bit Hashtbl.hash.
    assert all(0 <= x < 2**62 for x in (h, h_other))
    assert max(h, h_other) >= 2**30


@rocq_compiler
def test_failed_require_is_retried_once_a_dependency_reappears(tmp_path):
    # Use requires Mid, which requires Dep: Dep.vo goes missing.
    ws, use, compile_dep = dep_workspace(tmp_path)
    compile_dep(1)
    mid = ws / "Mid.v"
    mid.write_text("From W Require Export Dep.\n")
    subprocess.run(
        ["rocq", "c", "-Q", str(ws), "W", str(mid)], check=True, capture_output=True
    )
    use.write_text(use.read_text().replace("Import Dep", "Import Mid"))
    good = (ws / "Dep.vo").read_bytes()
    (ws / "Dep.vo").unlink()
    with Pyrocq(server=SERVER, workspace=str(ws)) as client:
        with pytest.raises(RocqError):
            client.start(str(use), "t")
        (d,) = client.get_state_at_pos(str(use), 1, 0).diagnostics
        assert "Dep" in d.message
        (ws / "Dep.vo").write_bytes(good)
        s = client.start(str(use), "t")
        assert s.diagnostics == []
        client.run(s, "reflexivity.")


ERRORS = (
    "Goal True /\\ True.\n"
    "Proof.\n"
    "  split. exact 0.\n"
    "  exact (I I).\n"
    "  Fail idtac.\n"
    "Check (1 + ).\n"
)


def test_diagnostics_have_the_range_of_the_error(rocq, tmp_path):
    p = tmp_path / "errors.v"
    p.write_text(ERRORS)
    lines = ERRORS.splitlines()
    s = rocq.get_state_at_pos(str(p), 10, 0)

    def text(d):
        assert d.range.start.line == d.range.end.line
        line = lines[d.range.start.line]
        return line[d.range.start.character : d.range.end.character]

    # The failing term, not the whole sentence; the whole sentence when the
    # error has no location of its own; the offending token of a syntax error.
    assert [text(d) for d in s.diagnostics] == ["0", "I I", "Fail idtac.", ")"]


def test_library_name_outside_the_load_path(rocq, tmp_path):
    for name, expected in [("plain.v", "plain.k"), ("not-an-ident.v", "Top.k")]:
        p = tmp_path / name
        p.write_text("Definition k := 0.\n")
        s = rocq.get_state_at_pos(str(p), 1, 0)
        rocq.run(s, f"Check {expected}.")  # fails when not the full name
