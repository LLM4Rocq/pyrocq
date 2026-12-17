"""
Shared fixtures for Pyrocq tests.

Pyrocq only talks to ``pyrocq-server`` over stdio: every client starts its
own server subprocess.  The server used is ``$PYROCQ_SERVER`` if set, else
the binary built by ``dune build``, else ``pyrocq-server`` on PATH.  Tests
needing a server are skipped when none is found.
"""

import os
import shutil
from pathlib import Path

import pytest

from pyrocq import Pyrocq

ROOT = Path(__file__).resolve().parent.parent


def _server() -> str | None:
    exe = os.environ.get("PYROCQ_SERVER")
    if exe:
        return exe
    built = ROOT / "_build" / "default" / "server" / "main.exe"
    if built.exists():
        return str(built)
    return shutil.which("pyrocq-server")


SERVER = _server()

# Make ``Pyrocq()`` (no explicit server) pick the same binary.
if SERVER is not None:
    os.environ["PYROCQ_SERVER"] = SERVER


@pytest.fixture(autouse=True)
def _run_from_root(monkeypatch):
    """Relative paths such as ``./examples/foo.v`` resolve from the repo root."""
    monkeypatch.chdir(ROOT)


@pytest.fixture(scope="session")
def pyrocq_server() -> str:
    """Path to the ``pyrocq-server`` executable (skip if not built)."""
    if SERVER is None:
        pytest.skip("pyrocq-server not found: run `dune build` or set PYROCQ_SERVER")
    return SERVER


@pytest.fixture(scope="function")
def connected_client(pyrocq_server):
    """Create and connect a Pyrocq client for each test."""
    client = Pyrocq(server=pyrocq_server)
    try:
        client.connect()
        yield client
    finally:
        client.close()
