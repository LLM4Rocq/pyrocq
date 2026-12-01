"""Memory use of the server: compiled libraries are loaded once per process
and shared by every document, and the documents it keeps are bounded."""

import json
import os
import select
import subprocess
import time

import pytest

from pyrocq import INVALID_PARAMS, MEMORY_LIMIT, UNKNOWN_STATE, Pyrocq, RocqError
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


LEMMA = "Lemma t : 1 + 1 = 2.\nProof.\n"


def test_least_recently_used_document_is_evicted(tmp_path, monkeypatch):
    monkeypatch.setenv("PYROCQ_MAX_DOCUMENTS", "2")
    a, b, c = (tmp_path / f"{n}.v" for n in "abc")
    for f in (a, b, c):
        f.write_text(LEMMA)
    with Pyrocq(server=SERVER) as client:
        sa = client.start(str(a), "t")
        sb = client.start(str(b), "t")
        # A cached document hands out the same state again.
        assert client.start(str(a), "t").st == sa.st
        # A third document evicts the least recently used one: b.
        client.start(str(c), "t")
        assert client.start(str(a), "t").st == sa.st
        # The state b handed out still works until released.
        assert client.goals(sb) is not None
        assert client.run(sb, "reflexivity.").proof_finished
        # b is checked again when requested again.
        sb2 = client.start(str(b), "t")
        assert sb2.st != sb.st
        assert client.run(sb2, "reflexivity.").proof_finished
        client.release([sb])
        with pytest.raises(RocqError) as e:
            client.goals(sb)
        assert e.value.code == UNKNOWN_STATE


def test_document_of_deleted_file_is_dropped(tmp_path):
    a, b = tmp_path / "a.v", tmp_path / "b.v"
    for f in (a, b):
        f.write_text(LEMMA)
    with Pyrocq(server=SERVER) as client:
        # Dropped when another document is opened.
        sa = client.start(str(a), "t")
        a.unlink()
        client.start(str(b), "t")
        a.write_text(LEMMA)
        sa2 = client.start(str(a), "t")
        assert sa2.st != sa.st
        assert client.run(sa, "reflexivity.").proof_finished
        # Dropped when it is requested and its file is missing.
        a.unlink()
        with pytest.raises(RocqError) as e:
            client.start(str(a), "t")
        assert e.value.code == INVALID_PARAMS
        a.write_text(LEMMA)
        assert client.start(str(a), "t").st != sa2.st


def test_one_off_files_do_not_accumulate(tmp_path):
    psutil = pytest.importorskip("psutil")
    src = "Require Import Arith.\nDefinition d (n : nat) := n + 1.\n"
    n = 30
    with Pyrocq(server=SERVER, workspace=str(tmp_path)) as client:
        rss = lambda: psutil.Process(client.process.pid).memory_info().rss / 2**20
        first = tmp_path / "first.v"
        first.write_text(src)
        client.toc(str(first))
        base = rss()
        for i in range(n):
            f = tmp_path / f"tmp{i}.v"
            f.write_text(src)
            client.toc(str(f))
            f.unlink()
        # Each new document used to read Arith again (~90 MB) and stay.
        assert (rss() - base) / n < 20


def test_compaction_waits_for_a_pending_request(tmp_path):
    # Collecting the heap after an answer is postponed while the client's
    # next request is already waiting, and done once nothing waits.
    env = dict(os.environ, PYROCQ_DEBUG="1", PYROCQ_MEMORY_MB="300")
    p = subprocess.Popen(
        [SERVER],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=env,
        cwd=tmp_path,
    )

    def send(*requests):
        p.stdin.write(b"".join(json.dumps(r).encode() + b"\n" for r in requests))
        p.stdin.flush()

    def request(id, method, params):
        return {"jsonrpc": "2.0", "id": id, "method": method, "params": params}

    def answer():
        return json.loads(p.stdout.readline())

    def log_line(deadline):
        while time.monotonic() < deadline:
            ready, _, _ = select.select([p.stderr], [], [], 1)
            if ready:
                line = p.stderr.readline().decode()
                if line.startswith("pyrocq-server: "):
                    return line.strip()
        pytest.fail("no log line")

    f = tmp_path / "f.v"
    f.write_text("")
    try:
        send(request(1, "get_root_state", {"file": str(f)}))
        root = answer()["result"]["st"]
        # The heap grows by 300 MB (over the 256 MB where collecting
        # starts); the next request is sent with it.
        send(
            request(2, "run", {"st": root, "tac": "Eval cbv in Nat.pow 2 24."}),
            request(3, "goals", {"st": root}),
        )
        assert answer()["error"]["code"] == MEMORY_LIMIT
        assert answer() == {"jsonrpc": "2.0", "id": 3, "result": None}
        deadline = time.monotonic() + 60
        assert "postponed" in log_line(deadline)
        assert "compacted" in log_line(deadline)
    finally:
        p.kill()
        p.wait()
        for s in (p.stdin, p.stdout, p.stderr):
            s.close()
