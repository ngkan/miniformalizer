from __future__ import annotations

import json
import re
from collections.abc import Callable
from contextlib import asynccontextmanager
from pathlib import Path
from typing import Any

from ..agent_sdk.session import ToolContext
from ..autoformalization.common.lean_checker import ServerPool
from ..autoformalization.common.lean_checker.pantograph_io import (
    AUTOIMPLICIT_OFF_LINES,
    imports_for_source,
    split_lean_header,
    with_autoimplicit_off,
)

_MAX_RESULT_CHARS = 20000
_MAX_GOALS = 20
_HEADER_DIRECTIVE_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import(?:\s+all)?\s+[\w.]+\s*$|^\s*module\s*$"
)

def _truncate(text: str, limit: int = _MAX_RESULT_CHARS) -> str:
    if len(text) <= limit:
        return text
    return text[:limit].rstrip() + f"\n...[truncated {len(text) - limit} chars]"

def _resolve_path(path: str | Path, root: Path | None) -> Path:
    p = Path(path).expanduser()
    if not p.is_absolute() and root is not None:
        p = root / p
    return p.resolve()

def _project_from_state(ctx: ToolContext | None) -> Path | None:
    if ctx is None:
        return None
    raw = ctx.state.get("project_dir") or ctx.state.get("_project_dir")
    return Path(raw).resolve() if raw is not None else None

def _target_from_state(ctx: ToolContext | None) -> Path | None:
    if ctx is None:
        return None
    raw = (
        ctx.state.get("target_file")
        or ctx.state.get("_target_file")
        or ctx.state.get("sketch_path")
    )
    if raw is None:
        return None
    project = _project_from_state(ctx)
    return _resolve_path(raw, project)

def _header_directive_lines(code: str) -> list[int]:
    return [
        i
        for i, line in enumerate(code.splitlines(), start=1)
        if _HEADER_DIRECTIVE_RE.match(line)
    ]

def _message_severity(message: object) -> str:
    sev = getattr(message, "severity", None)
    if sev is None and isinstance(message, dict):
        sev = message.get("severity")
    if isinstance(sev, str):
        return sev.lower()
    name = getattr(sev, "name", None)
    if isinstance(name, str):
        return name.lower()

    if sev == 1:
        return "error"
    if sev == 2:
        return "warning"
    if sev == 3:
        return "info"
    return str(sev).lower() if sev is not None else "info"

def _message_text(message: object) -> str:
    for attr in ("data", "message", "text"):
        value = getattr(message, attr, None)
        if value:
            return str(value).strip()
    if isinstance(message, dict):
        for key in ("data", "message", "text"):
            value = message.get(key)
            if value:
                return str(value).strip()
    return str(message).strip()

def _message_position(message: object, line_offset: int = 0) -> str:
    pos = getattr(message, "pos", None)
    if pos is not None:
        line = getattr(pos, "line", None)
        col = getattr(pos, "column", None)
        if line is not None:
            return f"L{max(1, line - line_offset)}:{col or 0}"
    if isinstance(message, dict):
        rng = message.get("fullRange") or message.get("range") or {}
        start = rng.get("start", {}) if isinstance(rng, dict) else {}
        if "line" in start:
            line = int(start.get("line", 0)) + 1 - line_offset
            return f"L{max(1, line)}:{start.get('character', 0)}"
    return "L?:?"

def _unit_messages(unit: object) -> list[object]:
    messages = getattr(unit, "messages", None)
    if messages is None and isinstance(unit, dict):
        messages = unit.get("messages")
    return list(messages or [])

def _format_compile_units(units: list[object], line_offset: int = 0) -> str:
    messages = [m for unit in units for m in _unit_messages(unit)]
    errors = [m for m in messages if _message_severity(m) == "error"]
    warnings = [m for m in messages if _message_severity(m) == "warning"]
    infos = [m for m in messages if _message_severity(m) == "info"]
    lines = [
        "LEAN SNIPPET OK"
        if not errors
        else f"LEAN SNIPPET FAILED ({len(errors)} error(s))"
    ]
    lines.append(f"errors={len(errors)}  warnings={len(warnings)}  info={len(infos)}")
    for message in messages[:40]:
        sev = _message_severity(message)
        pos = _message_position(message, line_offset)
        lines.append(f"{pos}  {sev}: {_message_text(message)}")
    if len(messages) > 40:
        lines.append(f"... {len(messages) - 40} more diagnostic(s) omitted")
    return _truncate("\n".join(lines))

def _format_decl_info(name: str, info: object) -> str:
    if not isinstance(info, dict):
        return _truncate(f"{name}\n{info}")

    lines = [name]
    for key in ("type", "module", "source"):
        if key in info and info[key] not in (None, ""):
            lines.append(f"{key}: {info[key]}")
    extra = {k: v for k, v in info.items() if k not in {"type", "module", "source"}}
    if extra:
        try:
            rendered = json.dumps(extra, ensure_ascii=False, default=str, indent=2)
        except TypeError:
            rendered = str(extra)
        lines.append(rendered)
    return _truncate("\n".join(lines))

def _format_sorry_goals(targets: list[object]) -> str:
    if not targets:
        return "No sorry goals found."

    lines = [f"{len(targets)} sorry goal(s)"]
    for i, target in enumerate(targets[:_MAX_GOALS], start=1):
        goal_state = getattr(target, "goal_state", None)
        rendered = str(goal_state if goal_state is not None else target).strip()
        lines.extend(["", f"goal {i}:", rendered or "<empty goal>"])
    if len(targets) > _MAX_GOALS:
        lines.append(f"\n... {len(targets) - _MAX_GOALS} more goal(s) omitted")
    return _truncate("\n".join(lines))

def make_pantograph_semantic_tools(
    project_dir: str | Path | None = None,
    *,
    target_file: str | Path | None = None,
    pantograph_project_dir: str | Path | None = None,
    pantograph_pool: object | None = None,
    max_servers: int = 1,
) -> list[Callable[..., Any]]:


    explicit_project = Path(project_dir).resolve() if project_dir is not None else None
    explicit_target = (
        _resolve_path(target_file, explicit_project)
        if target_file is not None
        else None
    )
    explicit_pantograph_project = (
        Path(pantograph_project_dir).resolve()
        if pantograph_project_dir is not None
        else None
    )
    owned_pools: dict[tuple[str, tuple[str, ...]], ServerPool] = {}

    def _configured_project(ctx: ToolContext | None) -> Path | None:
        return explicit_project or _project_from_state(ctx)

    def _configured_target(ctx: ToolContext | None) -> Path | None:
        return explicit_target or _target_from_state(ctx)

    async def _pool_for_imports(
        project: Path,
        imports: list[str],
    ) -> object | None:
        if pantograph_pool is not None:
            return pantograph_pool
        pantograph_project = explicit_pantograph_project or project
        key = (str(pantograph_project), tuple(imports))
        pool = owned_pools.get(key)
        if pool is None:
            pool = ServerPool(pantograph_project, imports, max_size=max_servers)
            owned_pools[key] = pool
        return pool

    @asynccontextmanager
    async def _lease_for_source(project: Path, source: str):
        imports = imports_for_source(source)
        pool = await _pool_for_imports(project, imports)
        if pool is None:
            yield None
            return
        async with pool.lease() as server:
            yield server

    @asynccontextmanager
    async def _lease_for_target(ctx: ToolContext | None):
        project = _configured_project(ctx)
        target = _configured_target(ctx)
        if project is None:
            raise RuntimeError("Pantograph tools need project_dir in tool state.")
        if target is None:
            raise RuntimeError("Pantograph tools need target_file in tool state.")
        source = target.read_text()
        async with _lease_for_source(project, source) as server:
            yield server

    async def lean_type_of(expr: str, tool_context: ToolContext | None = None) -> str:


        async with _lease_for_target(tool_context) as server:
            if server is None:
                return "Pantograph unavailable: failed to create a warm Lean server."
            try:
                typ = await server.expr_type_async(expr)
            except Exception as exc:
                return f"Lean type query failed: {type(exc).__name__}: {exc}"
        return _truncate(f"{expr} :\n{typ}")

    async def lean_decl_info(name: str, tool_context: ToolContext | None = None) -> str:


        async with _lease_for_target(tool_context) as server:
            if server is None:
                return "Pantograph unavailable: failed to create a warm Lean server."
            try:
                info = await server.env_inspect_async(
                    name,
                    print_value=False,
                    print_dependency=False,
                )
            except Exception as exc:
                return f"Lean declaration query failed: {type(exc).__name__}: {exc}"
        return _format_decl_info(name, info)

    async def lean_check_snippet(
        code: str,
        tool_context: ToolContext | None = None,
    ) -> str:


        bad_lines = _header_directive_lines(code)
        if bad_lines:
            where = ", ".join(str(n) for n in bad_lines[:5])
            return (
                "Rejected: do not include imports or module headers in "
                "lean_check_snippet. This tool runs in the target file's "
                f"imported environment. Header directive line(s): {where}."
            )

        run_options = (
            tool_context.state.get("_blueprint_options")
            if tool_context is not None
            else None
        )
        if run_options:
            prefixed = run_options.rstrip() + "\n" + code
            line_offset = run_options.rstrip().count("\n") + 1
        else:
            prefixed = with_autoimplicit_off(code)
            line_offset = AUTOIMPLICIT_OFF_LINES
        async with _lease_for_target(tool_context) as server:
            if server is None:
                return "Pantograph unavailable: failed to create a warm Lean server."
            try:
                units = await server.check_compile_async(
                    prefixed,
                    read_header=False,
                )
            except Exception as exc:
                return f"Lean snippet check failed: {type(exc).__name__}: {exc}"
        return _format_compile_units(list(units or []), line_offset)

    async def lean_sorry_goals(
        file_path: str,
        tool_context: ToolContext | None = None,
    ) -> str:


        project = _configured_project(tool_context)
        if project is None:
            return "Pantograph tools need project_dir in tool state."
        path = _resolve_path(file_path, project)
        try:
            source = path.read_text()
        except OSError as exc:
            return f"Error reading {path}: {exc}"
        _, body = split_lean_header(source)
        async with _lease_for_source(project, source) as server:
            if server is None:
                return "Pantograph unavailable: failed to create a warm Lean server."
            try:
                targets = await server.load_sorry_async(
                    with_autoimplicit_off(body)
                )
            except Exception as exc:
                return f"Lean sorry-goal query failed: {type(exc).__name__}: {exc}"
        return _format_sorry_goals(list(targets or []))

    async def _aclose() -> None:
        for pool in list(owned_pools.values()):
            await pool.close_all()
        owned_pools.clear()

    tools = [lean_type_of, lean_decl_info, lean_check_snippet, lean_sorry_goals]
    for tool in tools:
        tool.aclose = _aclose
    return tools
