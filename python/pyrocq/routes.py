"""The methods of pyrocq-server, with their parameter and response types.

Generated from protocol.atd by tools/gen_methods.ml. Do not edit.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum, unique
from typing import Any, Generic, Type, TypeVar

from . import protocol as p


@unique
class Method(str, Enum):
    INITIALIZE = "initialize"
    SET_WORKSPACE = "set_workspace"
    START = "start"
    RUN = "run"
    GOALS = "goals"
    GET_STATE_AT_POS = "get_state_at_pos"
    GET_ROOT_STATE = "get_root_state"
    CHECK = "check"
    TOC = "toc"
    STALE_LIBRARIES = "stale_libraries"
    ASSUMPTIONS = "assumptions"
    RELEASE = "release"
    SHUTDOWN = "shutdown"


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
        Route(Method.INITIALIZE, p.InitializeParams, p.InitializeResponse),
        Route(Method.SET_WORKSPACE, p.SetWorkspaceParams, p.SetWorkspaceResponse),
        Route(Method.START, p.StartParams, p.StartResponse),
        Route(Method.RUN, p.RunParams, p.RunResponse),
        Route(Method.GOALS, p.GoalsParams, p.GoalsResponse),
        Route(Method.GET_STATE_AT_POS, p.GetStateAtPosParams, p.GetStateAtPosResponse),
        Route(Method.GET_ROOT_STATE, p.GetRootStateParams, p.GetRootStateResponse),
        Route(Method.CHECK, p.CheckParams, p.CheckResponse),
        Route(Method.TOC, p.TocParams, p.TocResponse),
        Route(Method.STALE_LIBRARIES, p.StaleLibrariesParams, p.StaleLibrariesResponse),
        Route(Method.ASSUMPTIONS, p.AssumptionsParams, p.AssumptionsResponse),
        Route(Method.RELEASE, p.ReleaseParams, p.ReleaseResponse),
        Route(Method.SHUTDOWN, p.ShutdownParams, p.ShutdownResponse),
    ]
}
