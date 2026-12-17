"""Python client for ``pyrocq-server``.

The server speaks newline-delimited JSON-RPC 2.0 on stdin/stdout.  The
parameter and result types are those of :mod:`pyrocq.protocol`, generated
from ``protocol.atd`` (see :mod:`pyrocq.routes`).

One server serves any number of workspaces (see :meth:`Pyrocq.set_workspace`).
If the server dies, requests raise SERVER_DIED until :meth:`Pyrocq.connect`
starts a new one; states of the dead server are then refused.
"""

from __future__ import annotations

import itertools
import json
import os
import select
import shutil
import subprocess
from pathlib import Path
from typing import Any, Optional

from .protocol import (
    Assumption,
    AssumptionsParams,
    CheckParams,
    CheckResponse,
    Error,
    ErrorData,
    GetRootStateParams,
    GetStateAtPosParams,
    Goal,
    Goals,
    GoalsParams,
    InitializeParams,
    InitializeResponse,
    Position,
    ReleaseParams,
    RunParams,
    SetWorkspaceParams,
    StaleLibrariesParams,
    StaleLibrary,
    StartParams,
    State,
    TocElement,
    TocParams,
)
from .routes import ROUTES, Method

# Error codes (kept from petanque where clients rely on them).
ROCQ_ERROR = -32003
TIMEOUT = -32004  # a request ran out of time inside the server
THEOREM_NOT_FOUND = -32006
MEMORY_LIMIT = -32007  # run or assumptions hit the memory limit (PYROCQ_MEMORY_MB)
UNKNOWN_STATE = -32001
INVALID_PARAMS = -32602  # e.g. a missing file, an invalid project file
CLIENT_TIMEOUT = -33000
SERVER_DIED = -33001


# Generations number the servers started in this process, by any client:
# a state carries the generation of its server, so a state of another
# server (an earlier one of the same client, or another client's) is
# refused instead of naming an unrelated state.
_generations = itertools.count(1)


class RocqError(Exception):
    """An error reported by the server (or by the client for timeouts).

    *data* is what the server adds to some errors (see :class:`ErrorData`):
    where :meth:`Pyrocq.run` locates the error in its command, the
    sentence a document request was checking when its budget ran out, and
    what Rocq was doing then.  ``None`` when the server added nothing.
    """

    def __init__(self, code: int, message: str, data: Optional[ErrorData] = None):
        super().__init__(message)
        self.code = code
        self.message = message
        self.data = data

    def __repr__(self) -> str:
        return f"RocqError({self.code}, {self.message!r})"


def pp_goal(g: Goal) -> str:
    """A goal as Rocq displays it: hypotheses, then the conclusion."""
    hyps = "\n".join(
        f"{', '.join(h.names)}{' := ' + h.def_ if h.def_ else ''} : {h.ty}"
        for h in g.hyps
    )
    return f"{hyps}\n|-{g.ty}" if hyps else f"|-{g.ty}"


def find_server() -> str:
    """The server executable: ``$PYROCQ_SERVER``, else ``pyrocq-server`` on PATH."""
    exe = os.environ.get("PYROCQ_SERVER") or shutil.which("pyrocq-server")
    if not exe:
        raise FileNotFoundError(
            "pyrocq-server not found in PATH: install it with opam "
            "(opam pin add pyrocq https://github.com/llm4rocq/pyrocq.git) "
            "or set PYROCQ_SERVER"
        )
    return exe


class Pyrocq:
    """A connection to one ``pyrocq-server`` process."""

    def __init__(self, server: Optional[str] = None, workspace: Optional[str] = None):
        self.server = server
        self.workspace = str(Path(workspace).resolve()) if workspace else None
        self.process: Optional[subprocess.Popen[bytes]] = None
        self.generation = 0
        self._id = 0
        self._buf = b""

    # -- process -----------------------------------------------------------

    def connect(self) -> None:
        """Start the server, unless it is running.  After the server died,
        this is the only way to start a new one: the client never restarts
        it implicitly.  States of the previous server are then refused."""
        if self.process is not None and self.process.poll() is None:
            return
        self.process = subprocess.Popen(
            [self.server or find_server()],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            cwd=self.workspace,  # the server's default workspace
            # Own process group: a client can kill the server and its children with os.killpg.
            start_new_session=True,
        )
        self._buf = b""
        self.generation = next(_generations)

    def close(self) -> None:
        p, self.process = self.process, None
        if p is None:
            return
        try:
            if p.poll() is None and p.stdin:
                p.stdin.write(b'{"jsonrpc":"2.0","id":0,"method":"shutdown"}\n')
                p.stdin.flush()
                p.wait(timeout=2)
        except (OSError, subprocess.TimeoutExpired):
            pass
        if p.poll() is None:
            p.kill()
            p.wait()
        for s in (p.stdin, p.stdout):
            if s:
                s.close()

    def __enter__(self) -> "Pyrocq":
        self.connect()
        return self

    def __exit__(self, *exc: Any) -> None:
        self.close()

    # -- transport ---------------------------------------------------------

    def _readline(self, timeout: Optional[float]) -> bytes:
        assert self.process and self.process.stdout
        fd = self.process.stdout.fileno()
        while b"\n" not in self._buf:
            ready, _, _ = select.select([fd], [], [], timeout)
            if not ready:
                raise RocqError(CLIENT_TIMEOUT, f"Timeout on request {self._id}")
            chunk = os.read(fd, 1 << 16)
            if not chunk:
                raise RocqError(SERVER_DIED, "pyrocq-server exited")
            self._buf += chunk
        line, self._buf = self._buf.split(b"\n", 1)
        return line

    def query(
        self, method: str, params: Any = None, timeout: Optional[float] = None
    ) -> Any:
        """Send one request with JSON *params*; return the JSON result
        (raises :class:`RocqError`)."""
        self._require_server()
        assert self.process and self.process.stdin
        self._id += 1
        msg = {
            "jsonrpc": "2.0",
            "id": self._id,
            "method": method,
            "params": params or {},
        }
        try:
            self.process.stdin.write(json.dumps(msg).encode() + b"\n")
            self.process.stdin.flush()
        except BrokenPipeError:
            raise RocqError(SERVER_DIED, "pyrocq-server exited") from None
        # Skip what is not the answer: notifications (no id), and answers
        # to earlier requests the client gave up on.
        while True:
            resp = json.loads(self._readline(timeout))
            if resp.get("id") == self._id:
                break
        if "error" in resp:
            err = Error.from_json(resp["error"])
            raise RocqError(err.code, err.message, err.data)
        return resp["result"]

    def call(self, method: Method, params: Any, timeout: Optional[float] = None) -> Any:
        """Call *method* with its typed *params*; return its typed result."""
        route = ROUTES[method]
        assert isinstance(params, route.params), f"{method}: expected {route.params}"
        result = route.response.from_json(
            self.query(method.value, params.to_json(), timeout)
        )
        return getattr(result, "value", result)

    def _state(self, state: State) -> State:
        state.generation = self.generation
        return state

    def _require_server(self) -> None:
        """Start the server on first use; raise SERVER_DIED when it exited
        or was closed (see :meth:`connect`)."""
        if self.process is None and self.generation == 0:
            self.connect()
        elif self.process is None or self.process.poll() is not None:
            raise RocqError(
                SERVER_DIED,
                "pyrocq-server is not running (it exited or was closed); "
                "call connect() to start a new one",
            )

    def _st(self, state: State) -> int:
        """The server id of *state*; states of another server (an earlier
        one, or another client's) are refused: their ids would name
        unrelated states of this one."""
        self._require_server()
        if state.generation != self.generation:
            raise RocqError(
                UNKNOWN_STATE,
                f"state {state.st} belongs to another pyrocq-server "
                "(restarted, or another client's)",
            )
        return state.st

    @staticmethod
    def _file(file: str) -> str:
        return str(Path(file).resolve())

    # -- API ---------------------------------------------------------------

    def initialize(self) -> InitializeResponse:
        """Server and Rocq versions, and the workspace in use."""
        return self.call(Method.INITIALIZE, InitializeParams(workspace=self.workspace))

    def set_workspace(self, dir: str) -> list[str]:
        """Use the load path of *dir*'s project file for the files under
        *dir* (and for files outside every workspace set so far).  States of
        other workspaces stay valid.  Returns the warnings reading the
        project file gave (e.g. unknown arguments, which are ignored)."""
        self.workspace = str(Path(dir).resolve())
        if self.process is None and self.generation == 0:
            self.connect()  # first use: start the server in *dir*
        # Also on first use, so that an invalid project file raises here.
        params = SetWorkspaceParams(dir=self.workspace)
        return self.call(Method.SET_WORKSPACE, params).warnings

    @staticmethod
    def _wait(timeout: Optional[float]) -> Optional[float]:
        """How long the client waits for a request whose *timeout* is a
        budget inside the server: a little longer than the server."""
        return None if timeout is None else timeout + 5.0

    def start(
        self,
        file: str,
        thm: str,
        timeout: Optional[float] = None,
        skip_proofs: bool = False,
    ) -> State:
        """The state right after the statement of *thm* in *file*.
        *timeout* bounds the checking of *file* inside the server (TIMEOUT
        error); the client waits a little longer before giving up.  With
        *skip_proofs*, the proofs before *thm* may be skipped, as
        ``rocq c -vos`` does (their lemmas are admitted in the state: see
        ``State.skipped_proofs``)."""
        params = StartParams(
            file=self._file(file), thm=thm, timeout=timeout, skip_proofs=skip_proofs
        )
        return self._state(self.call(Method.START, params, self._wait(timeout)))

    def run(self, state: State, cmd: str, timeout: Optional[float] = None) -> State:
        """Run the sentences of *cmd* from *state*.  *timeout* bounds the run
        inside Rocq (TIMEOUT error); the client waits a little longer before
        giving up.  A sentence over the memory limit raises MEMORY_LIMIT."""
        params = RunParams(st=self._st(state), tac=cmd, timeout=timeout)
        return self._state(self.call(Method.RUN, params, self._wait(timeout)))

    def complete_goals(
        self, state: State, timeout: Optional[float] = None
    ) -> Optional[Goals]:
        """All goals of *state*, or ``None`` when no proof is open."""
        return self.call(Method.GOALS, GoalsParams(st=self._st(state)), timeout)

    def goals(self, state: State, timeout: Optional[float] = None) -> list[Goal]:
        """The focused goals of *state*."""
        r = self.complete_goals(state, timeout)
        return r.goals if r else []

    def get_state_at_pos(
        self,
        file: str,
        line: int,
        character: int,
        timeout: Optional[float] = None,
        skip_proofs: bool = False,
    ) -> State:
        """The state after the sentence at (0-based) *line*/*character*.
        *timeout*, *skip_proofs*: as for :meth:`start`."""
        params = GetStateAtPosParams(
            file=self._file(file),
            position=Position(line=line, character=character),
            timeout=timeout,
            skip_proofs=skip_proofs,
        )
        return self._state(
            self.call(Method.GET_STATE_AT_POS, params, self._wait(timeout))
        )

    def get_root_state(self, file: str, timeout: Optional[float] = None) -> State:
        """The state before the first sentence of *file*.  It checks no
        sentence: *timeout* only bounds how long the client waits (as for
        :meth:`goals`), not the work of the server."""
        params = GetRootStateParams(file=self._file(file))
        return self._state(self.call(Method.GET_ROOT_STATE, params, timeout))

    def check(
        self,
        file: str,
        max_errors: Optional[int] = None,
        timeout: Optional[float] = None,
    ) -> CheckResponse:
        """Check *file* up to its end, or until its checked sentences hold
        *max_errors* errors.  Sentences checked by earlier requests are not
        checked again.  Running out of *timeout* is not an error: the
        result says how far checking got (``interrupted``, ``checked_upto``)."""
        params = CheckParams(
            file=self._file(file), max_errors=max_errors, timeout=timeout
        )
        return self.call(Method.CHECK, params, self._wait(timeout))

    def toc(self, file: str, timeout: Optional[float] = None) -> list[TocElement]:
        """The declarations of *file*, in order (constructors and fields as
        children of their inductive).  *timeout*: as for :meth:`start`."""
        params = TocParams(file=self._file(file), timeout=timeout)
        return self.call(Method.TOC, params, self._wait(timeout))

    def stale_libraries(
        self, state: State, timeout: Optional[float] = None
    ) -> list[StaleLibrary]:
        """The libraries *state* loaded whose file changed on disk since
        (rebuilt, replaced or removed), by any process."""
        return self.call(
            Method.STALE_LIBRARIES, StaleLibrariesParams(st=self._st(state)), timeout
        )

    def assumptions(
        self, state: State, name: str, timeout: Optional[float] = None
    ) -> list[Assumption]:
        """What ``Print Assumptions`` *name* lists on *state*: the kernel name
        of each assumption (its full path, whatever *state* imports), its
        kind (see ``protocol.atd``) and type; empty when *name* is closed
        under the global context.  *timeout*: as for :meth:`run`."""
        params = AssumptionsParams(st=self._st(state), name=name, timeout=timeout)
        return self.call(Method.ASSUMPTIONS, params, self._wait(timeout))

    def release(self, states: list[State]) -> None:
        """Let the server free *states*."""
        ids = [s.st for s in states if s.generation == self.generation]
        self.call(Method.RELEASE, ReleaseParams(states=ids))
