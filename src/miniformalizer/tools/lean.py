from __future__ import annotations

import os
from pathlib import Path

from ..agent_sdk.mcp import MCPToolset
from ..agent_sdk.skills import SkillToolset, load_skill_from_dir
from .lean_check import make_lean_check_tool, make_lean_diagnostic_tool

_SKILLS_DIR = Path(__file__).parent.parent / "skills"

def lean4_skill_toolset() -> SkillToolset:

    skill = load_skill_from_dir(_SKILLS_DIR / "lean4")
    return SkillToolset(skills=[skill])

def lean_lsp_mcp_toolset(project_path: str | Path | None = None) -> MCPToolset:

    env: dict[str, str] | None = None
    abs_project: Path | None = None
    if project_path is not None:
        try:
            abs_project = Path(project_path).resolve()
        except (TypeError, OSError):
            pass

    disabled = ""
    disabled = (
        "lean_loogle,lean_leanfinder,lean_leansearch,lean_build,"
        "lean_run_code,lean_local_search"
    )
    if abs_project is not None:
        env = dict(os.environ)
        env.update(
            {
                "LEAN_PROJECT_PATH": str(abs_project),
                "LEAN_MCP_DISABLED_TOOLS": disabled,
            }
        )

    def _lock_project_path(kwargs: dict) -> dict:
        if "lean_project_path" in kwargs:
            return {**kwargs, "lean_project_path": None}
        return kwargs

    _root = abs_project if abs_project is not None else Path.cwd()

    def _resolve_file_path(kwargs: dict) -> dict:
        raw = kwargs.get("file_path")
        if raw is not None and not Path(raw).is_absolute():
            return {**kwargs, "file_path": str((_root / raw).resolve())}
        return kwargs

    _absolute_file_path_tools = {
        "lean_references",
        "lean_verify",
        "lean_code_actions",
        "lean_get_widgets",
        "lean_get_widget_source",
    }

    arg_transforms = {
        "lean_build": _lock_project_path,
        **{name: _resolve_file_path for name in _absolute_file_path_tools},
    }

    return MCPToolset(
        command="uvx",
        args=["lean-lsp-mcp"],
        env=env,
        timeout=120.0,
        call_timeout=180.0,
        arg_transforms=arg_transforms,
    )

__all__ = [
    "lean4_skill_toolset",
    "lean_lsp_mcp_toolset",
    "make_lean_check_tool",
    "make_lean_diagnostic_tool",
]
