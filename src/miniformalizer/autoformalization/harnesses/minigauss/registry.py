from __future__ import annotations

from collections.abc import Callable
from typing import Any

from .agents.prover import build_brainstorm_prover, build_loop_prover, build_prover

AgentBuilder = Callable[..., Any]

AGENTS: dict[str, AgentBuilder] = {
    "brainstorm_prover":   build_brainstorm_prover,
    "loop_prover":         build_loop_prover,
    "prover":              build_prover,
}

WORKFLOW_TO_AGENT: dict[str, str] = {
    "prove":           "prover",
    "autoprove":       "prover",
    "loop_prove":      "loop_prover",
}

DEFAULT_AGENT = "prover"

def agent_names() -> list[str]:

    return sorted(AGENTS.keys())

def get_builder(name: str) -> AgentBuilder:

    try:
        return AGENTS[name]
    except KeyError as exc:
        raise KeyError(
            f"unknown agent: {name!r}. available: {agent_names()}"
        ) from exc

def resolve_workflow(workflow: str | None) -> str:

    if not workflow:
        return DEFAULT_AGENT
    return WORKFLOW_TO_AGENT.get(workflow, DEFAULT_AGENT)
