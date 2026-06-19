from __future__ import annotations

import bisect
from collections.abc import Callable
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
from ..autoformalization.common.lean_diagnostics import (
    Diagnostic,
    Range,
    count_errors,
    count_sorry,
    verify_file,
)

_MAX_DIAGNOSTICS = 40
_MAX_DIAGNOSTIC_CHARS = 8000
_MAX_GOALS_REPORTED = 8
_MAX_GOAL_CHARS = 6000

_MAX_INVOCATIONS = 80
_MAX_TRACE_CHARS = 9000
_MAX_INV_GOAL_CHARS = 700

_MAX_ERROR_REGIONS = 4

def _resolve_path(file_path: str | Path, root: Path | None) -> Path:
    path = Path(file_path).expanduser()
    if not path.is_absolute() and root is not None:
        path = root / path
    return path.resolve()

def _project_from_state(ctx: ToolContext | None) -> Path | None:
    if ctx is None:
        return None
    raw = ctx.state.get("project_dir") or ctx.state.get("_project_dir")
    return Path(raw).resolve() if raw is not None else None

async def _pantograph_check(text: str, server: object) -> tuple[bool, list[Diagnostic], list[str]]:
    from pantograph.server import Severity

    _, body = split_lean_header(text)
    units = await server.check_compile_async(
        with_autoimplicit_off(body), read_header=False
    )

    diags: list[Diagnostic] = []
    error_goals: list[str] = []
    for unit in units:
        has_error = False
        for msg in getattr(unit, "messages", []) or []:
            sev = (
                "error"
                if msg.severity == Severity.ERROR
                else "warning"
                if msg.severity == Severity.WARNING
                else "info"
            )
            if sev == "error":
                has_error = True
            pos = getattr(msg, "pos", None)

            line = max(0, pos.line - 1 - AUTOIMPLICIT_OFF_LINES) if pos else 0
            col = pos.column if pos else 0
            diags.append(
                Diagnostic(
                    range=Range(line, col, line, col + 1),
                    severity=sev,
                    message=msg.data.strip(),
                )
            )
        if has_error:
            goal_state = getattr(unit, "goal_state", None)
            if goal_state is not None and not getattr(goal_state, "is_solved", False):
                rendered = str(goal_state).strip()
                if rendered:
                    error_goals.append(rendered)

    return count_errors(diags) == 0, diags, error_goals

async def _sorry_goal_states(text: str, server: object) -> list[str]:
    _, body = split_lean_header(text)
    try:
        targets = await server.load_sorry_async(
            with_autoimplicit_off(body)
        )
    except Exception:
        return []

    rendered: list[str] = []
    for target in targets:
        goal_state = getattr(target, "goal_state", None)
        if goal_state is None or getattr(goal_state, "is_solved", False):
            continue
        text = str(goal_state).strip()
        if text:
            rendered.append(text)
    return rendered

def _render_diagnostics(diags: list[Diagnostic]) -> list[str]:
    if not diags:
        return []

    lines = ["", "-- diagnostics --"]
    budget = _MAX_DIAGNOSTIC_CHARS
    shown = 0
    for diag in diags[:_MAX_DIAGNOSTICS]:
        msg = diag.message.replace("\n", "\n    ")
        line = f"L{diag.range.start_line + 1}:{diag.range.start_col}  {diag.severity}: {msg}"
        if len(line) > budget:
            line = line[:budget].rstrip() + "\n    ... (truncated)"
        lines.append(line)
        shown += 1
        budget -= len(line)
        if budget <= 0:
            break
    if shown < len(diags):
        lines.append(f"... {len(diags) - shown} more diagnostic(s) omitted")
    return lines

def _render_goals(header: str, goals: list[str]) -> list[str]:
    if not goals:
        return []

    lines = ["", header if len(goals) == 1 else f"{header}  [{len(goals)} total]"]
    budget = _MAX_GOAL_CHARS
    shown = 0
    for i, goal in enumerate(goals[:_MAX_GOALS_REPORTED], start=1):
        if len(goal) > budget:
            goal = goal[:budget].rstrip() + "\n  ... (truncated)"
        lines.append(f"goal {i}/{len(goals)}:")
        lines.append(goal)
        shown = i
        budget -= len(goal)
        if budget <= 0:
            break
    if shown < len(goals):
        lines.append(f"... {len(goals) - shown} more goal(s) omitted")
    return lines

def _indent(text: str, prefix: str = "      ") -> str:
    return "\n".join(prefix + ln for ln in text.splitlines()) if text else prefix + "·"

def _invocation_block(idx: int, inv: object, prev_after: str | None, *, focus: bool) -> str:

    tac = " ".join(inv.tactic.split())
    if len(tac) > 200:
        tac = tac[:200].rstrip() + " …"
    before = inv.before.strip()
    after = inv.after.strip()
    block = [f"[{idx}]{' «HERE» ' if focus else ' '}{tac}"]
    if not before:
        block.append("  before: (no goals — nothing to act on)")
    elif before != (prev_after or ""):
        block.append("  before:")
        block.append(_indent(before[:_MAX_INV_GOAL_CHARS]))
    if after:
        block.append("  after:")
        block.append(_indent(after[:_MAX_INV_GOAL_CHARS]))
    else:
        block.append("  after: (no goals — this tactic closed all goals)")
    return "\n".join(block)

def _assign_lines(code: str, invs: list) -> list[int]:

    if not code:
        return [1] * len(invs)
    starts = [0]
    for i, ch in enumerate(code):
        if ch == "\n":
            starts.append(i + 1)
    out: list[int] = []
    cursor = 0
    last = 1
    for inv in invs:
        head = inv.tactic.split("\n", 1)[0].strip()[:30]
        idx = code.find(head, cursor) if head else -1
        if idx == -1 and len(head) > 12:
            idx = code.find(head[:12], cursor)
        if idx != -1:
            last = bisect.bisect_right(starts, idx)
            cursor = idx + max(1, len(head))
        out.append(last)
    return out

def _first_token(s: str) -> str:
    s = " ".join(s.split())
    return s.split(" ", 1)[0] if s else ""

def _center_for_error(flat: list, inv_lines: list[int], code: str, err_line: int) -> int:

    src_lines = code.splitlines()
    target = src_lines[err_line - 1].strip() if 1 <= err_line <= len(src_lines) else ""
    tok = _first_token(target)
    pool = (
        [i for i in range(len(flat)) if _first_token(flat[i][1].tactic) == tok]
        if tok
        else []
    )
    if not pool:
        pool = list(range(len(flat)))
    return min(pool, key=lambda i: (abs(inv_lines[i] - err_line), -i))

def _error_lines(units: list) -> list[int]:

    out: list[int] = []
    seen: set[int] = set()
    for u in units:
        for m in getattr(u, "messages", None) or []:
            sev = getattr(m, "severity", None)
            name = getattr(sev, "name", None) or str(sev)
            if str(name).upper() != "ERROR":
                continue
            pos = getattr(m, "pos", None)
            line = getattr(pos, "line", None)
            if line and line not in seen:
                seen.add(line)
                out.append(line)
    return out

def _render_invocations(
    units: list, *, code: str = "", focus: str = "", window: int = 3
) -> str:

    flat = [
        (ui, inv)
        for ui, u in enumerate(units, start=1)
        for inv in (getattr(u, "invocations", None) or [])
    ]
    if not flat:
        return (
            "LEAN GOAL TRACE -- no tactic invocations found. The submission has no "
            "`by` proof to trace (a definition or term-mode proof), or it failed to "
            "parse. Use `lean_compile` to see diagnostics."
        )
    n_units = len({ui for ui, _ in flat})
    window = max(1, min(int(window), 40))
    inv_lines = _assign_lines(code, [inv for _, inv in flat])

    centers: list[int] = []
    note = ""
    if focus:
        needle = " ".join(focus.split()).lower()
        hits = [
            i
            for i, (_, inv) in enumerate(flat)
            if needle in " ".join(inv.tactic.split()).lower()
        ]
        if hits:
            centers = [hits[0]]
            note = f"focus `{focus}` → tactic [{hits[0] + 1}]" + (
                f" (first of {len(hits)} matches — add more tactic text to disambiguate)"
                if len(hits) > 1
                else ""
            )
        else:
            note = f"no tactic matched focus `{focus}`; using error / no-goals detection"
    if not centers:
        elines = _error_lines(units)
        if elines:
            centers = [_center_for_error(flat, inv_lines, code, el) for el in elines]
            note = note or (
                f"{len(elines)} error(s) detected — windowing ±{window} tactics around each"
            )
    if not centers:
        empties = [i for i, (_, inv) in enumerate(flat) if not inv.before.strip()]
        if empties:
            centers = [empties[0]]
            note = note or (
                f"auto-focus: tactic [{empties[0] + 1}] ran with no goals "
                "(the `No goals to be solved` signature)"
            )

    head_mode = not centers
    if head_mode:
        regions: list[tuple[int, int]] = [(0, len(flat))]
        center_set: set[int] = set()
        capped = 0
        note = note or "no errors or no-goals tactic found — showing from the start"
    else:
        center_set = set(centers)
        spans = sorted(
            (max(0, c - window), min(len(flat), c + window + 1)) for c in centers
        )
        merged: list[tuple[int, int]] = []
        for lo, hi in spans:
            if merged and lo <= merged[-1][1]:
                merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
            else:
                merged.append((lo, hi))
        capped = max(0, len(merged) - _MAX_ERROR_REGIONS)
        regions = merged[:_MAX_ERROR_REGIONS]

    lines = ["-- goal trace (before/after each tactic; from Lean's info tree) --", note]
    if capped:
        lines.append(f"… {capped} more error region(s) not shown — fix the ones below first")
    per_budget = (
        _MAX_TRACE_CHARS if head_mode else max(1500, _MAX_TRACE_CHARS // len(regions))
    )
    prev_hi = 0
    for lo, hi in regions:
        if lo > prev_hi:
            lines.append(f"\n… {lo - prev_hi} tactic(s) omitted …")
        budget = per_budget
        shown = 0
        cur_unit: int | None = None
        prev_after: str | None = None
        i = lo
        while i < hi and budget > 0 and shown < _MAX_INVOCATIONS:
            ui, inv = flat[i]
            if ui != cur_unit:
                header = f"\n# declaration {ui}/{n_units}"
                lines.append(header)
                budget -= len(header)
                cur_unit = ui
                prev_after = None
            block = _invocation_block(i + 1, inv, prev_after, focus=(i in center_set))
            lines.append(block)
            budget -= len(block)
            prev_after = inv.after.strip()
            i += 1
            shown += 1
        if i < hi:
            lines.append(f"… region truncated (budget); {hi - i} more tactic(s) here")
        prev_hi = max(prev_hi, hi)
    if prev_hi < len(flat):
        lines.append(f"\n… {len(flat) - prev_hi} later tactic(s) after the last region")
    return "\n".join(lines)

def _format_report(
    *,
    backend: str,
    ok: bool,
    diags: list[Diagnostic],
    sorry_count: int,
    error_goals: list[str],
    sorry_goals: list[str],
) -> str:
    err_n = count_errors(diags)
    warn_n = sum(1 for d in diags if d.severity == "warning")
    info_n = sum(1 for d in diags if d.severity == "info")

    if ok and err_n == 0 and sorry_count == 0 and not diags:
        return f"LEAN CHECK OK -- backend={backend}; 0 errors, 0 warnings, 0 sorry."

    lines = [
        f"backend={backend}",
        f"errors={err_n}  warnings={warn_n}  info={info_n}  sorry={sorry_count}",
    ]
    lines.extend(_render_diagnostics(diags))
    lines.extend(_render_goals("-- goal state at error --", error_goals))
    lines.extend(_render_goals("-- open goals at sorry --", sorry_goals))
    return "\n".join(lines)

def make_lean_diagnostic_tool(
    *,
    project_dir: str | Path | None = None,
    pantograph_project_dir: str | Path | None = None,
    pantograph_pool: object | None = None,
    max_servers: int = 1,
    include_sorry_goals: bool = True,
) -> Callable[..., Any]:


    explicit_project = Path(project_dir).resolve() if project_dir is not None else None
    explicit_pantograph_project = (
        Path(pantograph_project_dir).resolve()
        if pantograph_project_dir is not None
        else None
    )
    owned_pools: dict[tuple[str, tuple[str, ...]], ServerPool] = {}

    async def _pool_for(text: str, fallback_project: Path | None) -> object | None:
        if pantograph_pool is not None:
            return pantograph_pool
        project = explicit_pantograph_project or fallback_project
        if project is None:
            return None
        imports = tuple(imports_for_source(text))
        key = (str(project), imports)
        pool = owned_pools.get(key)
        if pool is None:
            pool = ServerPool(project, list(imports), max_size=max_servers)
            owned_pools[key] = pool
        return pool

    async def lean_diagnostic_messages(
        file_path: str,
        timeout: float = 120.0,
        tool_context: ToolContext | None = None,
    ) -> str:


        fallback_project = explicit_project or _project_from_state(tool_context)
        path = _resolve_path(file_path, fallback_project)
        try:
            text = path.read_text()
        except OSError as exc:
            return f"Error reading {path}: {exc}"

        sorry_n = count_sorry(text)
        pool = await _pool_for(text, fallback_project)
        if pool is not None:
            async with pool.lease() as server:
                if server is not None:
                    try:
                        ok, diags, error_goals = await _pantograph_check(text, server)
                        sorry_goals = (
                            await _sorry_goal_states(text, server)
                            if include_sorry_goals and sorry_n > 0
                            else []
                        )
                        return _format_report(
                            backend="pantograph",
                            ok=ok,
                            diags=diags,
                            sorry_count=sorry_n,
                            error_goals=error_goals,
                            sorry_goals=sorry_goals,
                        )
                    except Exception as exc:
                        lake_prefix = (
                            f"Pantograph failed ({type(exc).__name__}: {exc}); "
                            "fell back to lake.\n"
                        )
                        ok, diags = await verify_file(path, project_dir=fallback_project, timeout=timeout)
                        return lake_prefix + _format_report(
                            backend="lake",
                            ok=ok,
                            diags=diags,
                            sorry_count=sorry_n,
                            error_goals=[],
                            sorry_goals=[],
                        )

        ok, diags = await verify_file(path, project_dir=fallback_project, timeout=timeout)
        return _format_report(
            backend="lake",
            ok=ok,
            diags=diags,
            sorry_count=sorry_n,
            error_goals=[],
            sorry_goals=[],
        )

    async def _aclose() -> None:
        for pool in list(owned_pools.values()):
            await pool.close_all()
        owned_pools.clear()

    lean_diagnostic_messages.aclose = _aclose
    return lean_diagnostic_messages

def make_lean_compile_tool(
    *,
    project_dir: str | Path | None = None,
    pantograph_project_dir: str | Path | None = None,
    pantograph_pool: object | None = None,
    max_servers: int = 1,
    include_sorry_goals: bool = True,
) -> Callable[..., Any]:


    explicit_project = Path(project_dir).resolve() if project_dir is not None else None
    explicit_pantograph_project = (
        Path(pantograph_project_dir).resolve()
        if pantograph_project_dir is not None
        else None
    )
    owned_pools: dict[tuple[str, tuple[str, ...]], ServerPool] = {}

    async def _pool_for(
        text: str, fallback_project: Path | None, ctx: ToolContext | None
    ) -> object | None:
        if pantograph_pool is not None:
            return pantograph_pool
        if ctx is not None and ctx.state.get("_pantograph_pool") is not None:
            return ctx.state["_pantograph_pool"]
        project = explicit_pantograph_project or fallback_project
        if project is None:
            return None
        imports = tuple(imports_for_source(text))
        key = (str(project), imports)
        pool = owned_pools.get(key)
        if pool is None:
            pool = ServerPool(project, list(imports), max_size=max_servers)
            owned_pools[key] = pool
        return pool

    async def lean_compile(
        code: str,
        tool_context: ToolContext | None = None,
    ) -> str:

        timeout = 300.0

        fallback_project = explicit_project or _project_from_state(tool_context)
        sorry_n = count_sorry(code)
        pool = await _pool_for(code, fallback_project, tool_context)
        if pool is not None:
            async with pool.lease() as server:
                if server is not None:
                    try:
                        ok, diags, error_goals = await _pantograph_check(code, server)
                        sorry_goals = (
                            await _sorry_goal_states(code, server)
                            if include_sorry_goals and sorry_n > 0
                            else []
                        )
                        return _format_report(
                            backend="pantograph",
                            ok=ok,
                            diags=diags,
                            sorry_count=sorry_n,
                            error_goals=error_goals,
                            sorry_goals=sorry_goals,
                        )
                    except Exception as exc:
                        lake_prefix = (
                            f"Pantograph failed ({type(exc).__name__}: {exc}); "
                            "fell back to lake.\n"
                        )
                        ok, diags = await _lake_check_code(
                            code, fallback_project, timeout
                        )
                        return lake_prefix + _format_report(
                            backend="lake",
                            ok=ok,
                            diags=diags,
                            sorry_count=sorry_n,
                            error_goals=[],
                            sorry_goals=[],
                        )

        ok, diags = await _lake_check_code(code, fallback_project, timeout)
        return _format_report(
            backend="lake",
            ok=ok,
            diags=diags,
            sorry_count=sorry_n,
            error_goals=[],
            sorry_goals=[],
        )

    async def _aclose() -> None:
        for pool in list(owned_pools.values()):
            await pool.close_all()
        owned_pools.clear()

    lean_compile.aclose = _aclose
    return lean_compile

async def _tactic_invocations(code: str, server: object, project: Path) -> list:

    import tempfile

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=str(project), delete=False
    ) as fh:
        fh.write(code)
        tmp = Path(fh.name)
    try:
        return await server.tactic_invocations_async(str(tmp))
    finally:
        tmp.unlink(missing_ok=True)

def make_lean_trace_goals_tool(
    *,
    project_dir: str | Path | None = None,
    pantograph_project_dir: str | Path | None = None,
    pantograph_pool: object | None = None,
    max_servers: int = 1,
) -> Callable[..., Any]:

    explicit_project = Path(project_dir).resolve() if project_dir is not None else None
    explicit_pantograph_project = (
        Path(pantograph_project_dir).resolve()
        if pantograph_project_dir is not None
        else None
    )
    owned_pools: dict[tuple[str, tuple[str, ...]], ServerPool] = {}

    async def _pool_for(
        text: str, fallback_project: Path | None, ctx: ToolContext | None
    ) -> object | None:
        if pantograph_pool is not None:
            return pantograph_pool
        if ctx is not None and ctx.state.get("_pantograph_pool") is not None:
            return ctx.state["_pantograph_pool"]
        project = explicit_pantograph_project or fallback_project
        if project is None:
            return None
        imports = tuple(imports_for_source(text))
        key = (str(project), imports)
        pool = owned_pools.get(key)
        if pool is None:

            pool = ServerPool(
                project, list(imports), max_size=max_servers, server_timeout=300
            )
            owned_pools[key] = pool
        return pool

    async def lean_trace_goals(
        code: str,
        focus: str = "",
        window: int = 3,
        tool_context: ToolContext | None = None,
    ) -> str:

        fallback_project = explicit_project or _project_from_state(tool_context)
        pool = await _pool_for(code, fallback_project, tool_context)
        if pool is None:
            return (
                "lean_trace_goals needs a Pantograph server (none available). Use "
                "`lean_compile`, then add `trace_state` before the stuck tactic."
            )
        project = fallback_project or Path.cwd()
        async with pool.lease() as server:
            if server is None:
                return "Pantograph server unavailable for goal tracing."
            try:
                units = await _tactic_invocations(code, server, project)
            except Exception as exc:
                return (
                    f"Could not trace goals ({type(exc).__name__}: {exc}). Run "
                    "`lean_compile` to see the diagnostics; if the code parses, add "
                    "`trace_state` just before the stuck tactic to print its goal."
                )
        return _render_invocations(units, code=code, focus=focus, window=window)

    async def _aclose() -> None:
        for pool in list(owned_pools.values()):
            await pool.close_all()
        owned_pools.clear()

    lean_trace_goals.aclose = _aclose
    return lean_trace_goals

async def _lake_check_code(
    code: str, project: Path | None, timeout: float
) -> tuple[bool, list[Diagnostic]]:

    import tempfile

    root = project or Path.cwd()
    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=str(root), delete=False
    ) as fh:
        fh.write(code)
        tmp = Path(fh.name)
    try:
        return await verify_file(tmp, project_dir=project, timeout=timeout)
    finally:
        tmp.unlink(missing_ok=True)

def make_lean_check_tool(
    *,
    project_dir: str | Path | None = None,
) -> Callable[..., Any]:


    explicit_project = Path(project_dir).resolve() if project_dir is not None else None

    async def lean_check(
        file_path: str,
        timeout: float = 120.0,
        tool_context: ToolContext | None = None,
    ) -> str:


        fallback_project = explicit_project or _project_from_state(tool_context)
        path = _resolve_path(file_path, fallback_project)
        try:
            text = path.read_text()
        except OSError as exc:
            return f"Error reading {path}: {exc}"

        sorry_n = count_sorry(text)
        ok, diags = await verify_file(path, project_dir=fallback_project, timeout=timeout)
        return _format_report(
            backend="lake",
            ok=ok,
            diags=diags,
            sorry_count=sorry_n,
            error_goals=[],
            sorry_goals=[],
        )

    return lean_check
