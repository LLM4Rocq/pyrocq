"""The client's transport, against a fake server (no pyrocq-server needed)."""

import sys

from pyrocq import Pyrocq

# Answers every request after sending JSON-RPC notifications (messages
# without an id), as a server reporting progress would.
FAKE_SERVER = """\
import json, sys
for line in sys.stdin:
    req = json.loads(line)
    for i in range(3):
        note = {"jsonrpc": "2.0", "method": "progress", "params": {"step": i}}
        sys.stdout.write(json.dumps(note) + "\\n")
    sys.stdout.flush()
    result = {"echo": req["method"], "params": req.get("params")}
    sys.stdout.write(json.dumps({"jsonrpc": "2.0", "id": req["id"], "result": result}) + "\\n")
    sys.stdout.flush()
    if req["method"] == "shutdown":
        break
"""


def test_notifications_are_ignored(tmp_path):
    script = tmp_path / "fake_server.py"
    script.write_text(f"#!{sys.executable}\n" + FAKE_SERVER)
    script.chmod(0o755)
    with Pyrocq(server=str(script)) as client:
        assert client.query("ping", {"x": 1}, timeout=10) == {
            "echo": "ping",
            "params": {"x": 1},
        }
        # The next request gets its own answer, not a leftover notification.
        assert client.query("pong", timeout=10)["echo"] == "pong"
