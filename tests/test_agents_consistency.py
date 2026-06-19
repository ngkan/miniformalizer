from __future__ import annotations

import re

import pytest

from miniformalizer.autoformalization.harnesses.minigauss import registry
from miniformalizer.agent_sdk.tool import Tool

_MCP_PROVIDED = {
    "lean_diagnostic_messages",
    "lean_goal",
    "lean_goal_at",
    "lean_hover",
    "lean_leansearch",
    "lean_loogle",
    "lean_multi_attempt",
    "lean_run_code",
    "lean_lsp_mcp_toolset",

    "list_directory",
    "directory_tree",
}

_DESCRIPTIVE_ONLY = {
    "verify_submission",
}

_TOOL_REF_RE = re.compile(r"`([a-z_][a-z_0-9]*)\(")

def _tool_names(agent) -> set[str]:
    names: set[str] = set()
    for t in getattr(agent, "tools", None) or []:
        if isinstance(t, Tool):
            names.add(t.name)
        elif callable(t):
            names.add(getattr(t, "__name__", ""))
        else:

            names.add(getattr(t, "name", "") or t.__class__.__name__)
    return {n for n in names if n}

def _mentioned_tools(prompt: str) -> set[str]:
    return set(_TOOL_REF_RE.findall(prompt))

@pytest.mark.parametrize("name", registry.agent_names())
def test_agent_builds(name: str) -> None:

    builder = registry.get_builder(name)
    agent = builder()
    assert agent is not None
    assert getattr(agent, "name", None), f"{name} has no display name"

@pytest.mark.parametrize("name", registry.agent_names())
def test_prompt_tool_consistency(name: str) -> None:

    builder = registry.get_builder(name)
    agent = builder()
    instruction = getattr(
        agent, "instruction", None
    ) or getattr(getattr(agent, "worker", None), "instruction", "")
    if not instruction:
        pytest.skip(f"{name} has no static instruction")

    registered = _tool_names(agent)

    worker = getattr(agent, "worker", None)
    if worker is not None:
        registered |= _tool_names(worker)

    mentioned = _mentioned_tools(instruction)
    unknown = mentioned - registered - _MCP_PROVIDED - _DESCRIPTIVE_ONLY
    assert not unknown, (
        f"agent {name!r} mentions tools in its prompt that are not registered "
        f"and not in the MCP/descriptive allowlists: {sorted(unknown)}"
    )
