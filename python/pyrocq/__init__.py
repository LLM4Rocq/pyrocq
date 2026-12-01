"""pyrocq: drive Rocq from Python through ``pyrocq-server``."""

from .client import (
    CLIENT_TIMEOUT,
    ROCQ_ERROR,
    SERVER_DIED,
    THEOREM_NOT_FOUND,
    TIMEOUT,
    UNKNOWN_STATE,
    Pyrocq,
    RocqError,
    find_server,
    pp_goal,
)
from .protocol import (
    Diagnostic,
    Goal,
    GoalHyp,
    Goals,
    InitializeResponse,
    Name,
    Position,
    Range,
    State,
    TocElement,
)
from .routes import ROUTES, Method, Route

__all__ = [
    "CLIENT_TIMEOUT",
    "ROCQ_ERROR",
    "SERVER_DIED",
    "THEOREM_NOT_FOUND",
    "TIMEOUT",
    "UNKNOWN_STATE",
    "Diagnostic",
    "Goal",
    "GoalHyp",
    "Goals",
    "InitializeResponse",
    "Method",
    "Name",
    "Position",
    "Pyrocq",
    "ROUTES",
    "Range",
    "RocqError",
    "Route",
    "State",
    "TocElement",
    "find_server",
    "pp_goal",
]
