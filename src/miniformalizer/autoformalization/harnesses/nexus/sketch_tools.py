from __future__ import annotations

import os
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from ....agent_sdk.session import ToolContext
from ...common.lean_diagnostics import (
    Diagnostic,
    Range,
    count_errors,
    count_sorry,
    verify_file,
)
from .markers import (
    BLOCK_END,
    BLOCK_START,
    VALUE_END,
    VALUE_START,
    MarkerError,
    Region,
    assert_edit_in_region,
    assert_only_regions_changed,
    parse_regions,
)

class SketchConventionError(ValueError):
    pass

_FORBIDDEN_PREFIXES: list[str] = [
    "import ",
    "set_option",
    "open ",
    "namespace ",
    "end ",
]

MAX_EDITS_PER_EPISODE = 90
MAX_SEARCH_LINES = 200

CONTEXT_WINDOW_LINES = 40

def _sketch_path(ctx: ToolContext) -> Path:
    raw = ctx.state.get("sketch_path")
    if raw is None:
        raise RuntimeError(
            "session.state['sketch_path'] not set — runner must populate it "
            "before invoking the agent"
        )
    return Path(raw)

def project_dir_from_state(ctx: ToolContext) -> Path | None:
    raw = ctx.state.get("project_dir")
    return Path(raw) if raw is not None else None

_MARKER_STRINGS = (BLOCK_START, BLOCK_END, VALUE_START, VALUE_END)

def _evolve_line_ranges(path: Path, ctx: ToolContext) -> list[tuple[int, int]]:

    cache = ctx.state.get("_evolve_cache")
    mtime = path.stat().st_mtime
    if cache is not None and cache["mtime"] == mtime:
        return cache["ranges"]

    ranges: list[tuple[int, int]] = []
    open_line: int | None = None
    for i, line in enumerate(path.read_text().splitlines(), start=1):
        stripped = line.strip()
        if stripped in (BLOCK_START, VALUE_START):
            open_line = i + 1
        elif stripped in (BLOCK_END, VALUE_END):
            if open_line is not None:
                ranges.append((open_line, i - 1))
                open_line = None

    ctx.state["_evolve_cache"] = {"mtime": mtime, "ranges": ranges}
    return ranges

def _hunks_in_regions(
    hunk_start: int, hunk_len: int, regions: list[tuple[int, int]]
) -> bool:

    hunk_end = hunk_start + max(hunk_len - 1, 0)
    return any(
        r_start <= hunk_start and hunk_end <= r_end for r_start, r_end in regions
    )

_HUNK_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")

def _parse_hunks(diff: str) -> list[tuple[int, int]]:

    hunks: list[tuple[int, int]] = []
    for line in diff.splitlines():
        m = _HUNK_RE.match(line)
        if m:
            start = int(m.group(1))
            count = int(m.group(2)) if m.group(2) is not None else 1
            hunks.append((start, count))
    return hunks

def _normalize_diff(diff: str, path: Path) -> str:

    if not diff.lstrip().startswith("---"):
        fname = path.name
        diff = f"--- {fname}\n+++ {fname}\n" + diff
    return diff

def _added_lines_from_diff(diff: str) -> str:

    return "\n".join(
        line[1:]
        for line in diff.splitlines()
        if line.startswith("+") and not line.startswith("+++")
    )

def _check_markers_in_diff(diff: str) -> str | None:

    for line in diff.splitlines():
        if not line or line[0] not in ("+", "-"):
            continue
        content = line[1:]
        for tag in _MARKER_STRINGS:
            if tag in content:
                return (
                    f"diff must not add or remove a marker line ({tag!r}). "
                    "Markers are frozen — hunks must lie strictly between marker lines."
                )
    return None

def _apply_patch(path: Path, diff: str) -> tuple[bool, str]:

    with tempfile.NamedTemporaryFile(mode="w", suffix=".patch", delete=False) as f:
        f.write(diff)
        patch_path = f.name

    try:
        with open(patch_path) as patch_f:
            result = subprocess.run(
                ["patch", "--no-backup-if-mismatch", "-u", str(path)],
                stdin=patch_f,
                capture_output=True,
                text=True,
                timeout=5,
            )
    finally:
        Path(patch_path).unlink(missing_ok=True)

    if result.returncode == 0:
        return True, result.stdout.strip()
    return False, result.stderr.strip() or result.stdout.strip()

def _assert_sketch_conventions(new_string: str) -> list[str]:

    warnings: list[str] = []
    new_stripped = new_string.strip()

    for line in new_string.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("--"):
            continue
        for prefix in _FORBIDDEN_PREFIXES:
            if stripped.startswith(prefix):
                raise SketchConventionError(
                    f"edits must not contain `{prefix.strip()}` statements "
                    "— imports, options, namespaces and opens are frozen"
                )

    noncomment = "\n".join(
        line for line in new_string.splitlines() if not line.strip().startswith("--")
    )
    if ";" in noncomment:
        warnings.append(
            "Section 3 convention: prefer one step per line; avoid `;`-joined tactics"
        )

    new_body = "\n".join(
        line for line in new_string.splitlines() if not line.strip().startswith("--")
    )
    if "sorry" in new_body:
        have_count = len(re.findall(r"\bhave\b", new_body))
        let_count = len(re.findall(r"\blet\b", new_body))
        sorry_count = len(re.findall(r"\bsorry\b", new_body))
        if have_count + let_count == 0 and sorry_count > 0:
            warnings.append(
                "Section 3 convention: bind relevant hypotheses with `have` "
                "or `let` before using `sorry` — this reduces context for "
                "automated provers"
            )

    return warnings

class _LocateError(Exception):


    def __init__(self, reason: str) -> None:
        super().__init__(reason)
        self.reason = reason

def _is_search_fence(line: str) -> bool:
    s = line.strip()
    return s.startswith("<<<<<<<") and "SEARCH" in s

def _is_replace_fence(line: str) -> bool:
    s = line.strip()
    return s.startswith(">>>>>>>") and "REPLACE" in s

def _is_divider(line: str) -> bool:
    s = line.strip()
    return len(s) >= 5 and set(s) == {"="}

def _assert_edits_is_str(edits: Any) -> None:

    if isinstance(edits, str):
        return
    raise ValueError(
        f"`edits` must be a SINGLE string, got {type(edits).__name__}. Do NOT "
        "pass a list/array (or an object) of edits. Put your aider block(s) in "
        "one string — `<<<<<<< SEARCH\\n…\\n=======\\n…\\n>>>>>>> REPLACE` — and "
        "stack multiple edits by concatenating the blocks within that one string."
    )

def _parse_sr_blocks(edits: str) -> list[tuple[str, str]]:

    lines = edits.splitlines()
    blocks: list[tuple[str, str]] = []
    i, n = 0, len(lines)
    while i < n:
        if not _is_search_fence(lines[i]):
            i += 1
            continue
        i += 1
        search_lines: list[str] = []
        while i < n and not _is_divider(lines[i]):
            if _is_search_fence(lines[i]) or _is_replace_fence(lines[i]):
                raise ValueError(
                    "malformed block: SEARCH section must be terminated by a "
                    "'=======' divider before the next marker"
                )
            search_lines.append(lines[i])
            i += 1
        if i >= n:
            raise ValueError(
                "malformed block: SEARCH section was never terminated by a "
                "'=======' divider"
            )
        i += 1
        replace_lines: list[str] = []
        while i < n and not _is_replace_fence(lines[i]):
            if _is_search_fence(lines[i]) or _is_divider(lines[i]):
                raise ValueError(
                    "malformed block: REPLACE section must be terminated by a "
                    "'>>>>>>> REPLACE' line"
                )
            replace_lines.append(lines[i])
            i += 1
        if i >= n:
            raise ValueError(
                "malformed block: REPLACE section was never terminated by a "
                "'>>>>>>> REPLACE' line"
            )
        i += 1
        blocks.append(("\n".join(search_lines), "\n".join(replace_lines)))

    if not blocks:
        raise ValueError(
            "no SEARCH/REPLACE blocks found. Format each edit as:\n"
            "<<<<<<< SEARCH\n<lines currently in the file>\n=======\n"
            "<lines to replace them with>\n>>>>>>> REPLACE"
        )
    return blocks

def _locate_empty_search(text: str, regions: list[Region]) -> tuple[int, int]:

    if not regions:
        raise _LocateError("no editable regions found")

    offset = 0
    run_start: int | None = None
    for raw_line in text.splitlines(keepends=True):
        line_end = offset + len(raw_line)
        if not raw_line.strip():
            if run_start is None:
                run_start = offset
        else:
            if run_start is not None:

                for r in regions:
                    if run_start >= r.start and offset <= r.end:

                        return max(run_start, r.start), min(offset, r.end)
            run_start = None
        offset = line_end

    if run_start is not None:
        for r in regions:
            if run_start >= r.start and offset <= r.end:
                return max(run_start, r.start), min(offset, r.end)

    raise _LocateError(
        "empty SEARCH block: no blank lines found inside any editable region. "
        "Use a non-empty SEARCH to anchor the insert."
    )

_ECHO_LINE_PREFIX_RE = re.compile(r"^\s*\d+\| ?")

def _strip_echo_artifacts(search: str) -> str:

    lines = search.split("\n")
    while lines and lines[-1].strip() in ("... (truncated)", "..."):
        lines.pop()
    cleaned = [_ECHO_LINE_PREFIX_RE.sub("", ln) for ln in lines]
    return "\n".join(cleaned)

def _locate(text: str, search: str) -> str:

    search = _strip_echo_artifacts(search)
    if not search.strip():
        raise _LocateError(
            "SEARCH block is empty. To insert code, SEARCH for an existing "
            "anchor line and repeat it in REPLACE followed by the new lines."
        )

    count = text.count(search)
    if count == 1:
        return search
    if count > 1:
        raise _LocateError(
            f"SEARCH text matches {count} places — add surrounding interior "
            "lines so it appears exactly once."
        )

    text_lines = text.split("\n")
    search_lines = search.split("\n")
    norm_search = [ln.strip() for ln in search_lines]
    win = len(search_lines)
    matches: list[int] = [
        start
        for start in range(0, len(text_lines) - win + 1)
        if [ln.strip() for ln in text_lines[start : start + win]] == norm_search
    ]
    if len(matches) == 1:
        start = matches[0]
        return "\n".join(text_lines[start : start + win])
    if len(matches) > 1:
        raise _LocateError(
            f"SEARCH text matches {len(matches)} places (ignoring indentation) "
            "— add surrounding interior lines so it appears exactly once."
        )
    raise _LocateError("SEARCH text not found in the file (even ignoring indentation).")

_REGION_ECHO_MAX_LINES = 200

def _line_at_offset(text: str, offset: int) -> int:

    return text.count("\n", 0, offset) + 1

def _echo_context(text: str, replace_start: int, replace_end: int, window: int = CONTEXT_WINDOW_LINES) -> str:

    all_lines = text.split("\n")
    total = len(all_lines)

    replace_first = _line_at_offset(text, replace_start)

    replace_last = _line_at_offset(text, max(replace_start, replace_end - 1))

    ctx_start = max(1, replace_first - window)
    ctx_end = min(total, replace_last + window)

    width = len(str(ctx_end))
    lines_out: list[str] = [f"-- context around edit (lines {ctx_start}–{ctx_end}) --"]
    for lineno in range(ctx_start, ctx_end + 1):
        idx = lineno - 1
        prefix = f"{lineno:>{width}}| "
        if lineno == replace_first:
            lines_out.append("-- (replaced) --")
        lines_out.append(prefix + all_lines[idx])
        if lineno == replace_last:
            lines_out.append("-- (end replaced) --")

    lines_out.append("(copy 1-2 lines verbatim as your next SEARCH anchor — drop the `NN| ` prefix)")
    return "\n".join(lines_out)

def _format_regions(
    text: str, regions: list[Region], max_lines: int = _REGION_ECHO_MAX_LINES
) -> str:

    out: list[str] = []
    for idx, r in enumerate(regions, start=1):
        body = text[r.start : r.end].rstrip("\n")
        first_line = _line_at_offset(text, r.start)
        lines = body.split("\n")
        last_line = first_line + len(lines) - 1
        width = len(str(last_line))

        def numbered(start_idx: int, stop_idx: int) -> list[str]:
            return [
                f"{first_line + j:>{width}}| {lines[j]}"
                for j in range(start_idx, stop_idx)
            ]

        header = (
            f"--- editable region {idx} ({r.kind}) lines {first_line}-{last_line} ---"
        )
        if len(lines) <= max_lines:
            rendered = numbered(0, len(lines))
        else:
            head = max_lines * 2 // 3
            tail = max_lines - head
            omit_from = first_line + head
            omit_to = last_line - tail
            rendered = (
                numbered(0, head)
                + [
                    f"   [lines {omit_from}-{omit_to} omitted — "
                    f"anchor on the lines shown above/below]"
                ]
                + numbered(len(lines) - tail, len(lines))
            )
        out.append(header + "\n" + "\n".join(rendered))
    if not out:
        return "(no editable regions found)"
    return (
        "\n".join(out)
        + "\n(copy 1-2 lines verbatim as your SEARCH anchor — drop the `NN| ` "
        "line-number prefix; it is not part of the file)"
    )

async def search_replace(edits: str, tool_context: ToolContext) -> str:

    path = _sketch_path(tool_context)

    async def _rejected(message: str) -> str:

        return message

    try:
        _assert_edits_is_str(edits)
        blocks = _parse_sr_blocks(edits)
    except ValueError as exc:
        return await _rejected(f"REJECTED: {exc}")

    edit_count = tool_context.state.get("_edit_count", 0)
    if edit_count + len(blocks) > MAX_EDITS_PER_EPISODE:
        return await _rejected(
            f"REJECTED: edit limit reached ({MAX_EDITS_PER_EPISODE} per episode)"
        )

    original_text = path.read_text()
    text = original_text
    warnings: list[str] = []

    last_replace_start: int = 0
    last_replace_end: int = 0

    for n_block, (search, replace) in enumerate(blocks, start=1):
        try:
            regions = parse_regions(text)
        except MarkerError as exc:
            return await _rejected(f"REJECTED: {exc}")

        if not search.strip():

            try:
                span_start, span_end = _locate_empty_search(text, regions)
            except _LocateError as exc:
                return await _rejected(f"REJECTED: block {n_block}: {exc.reason}")
            try:
                warnings.extend(_assert_sketch_conventions(replace))
            except SketchConventionError as exc:
                return await _rejected(f"REJECTED: block {n_block}: {exc}")

            following = text[span_end:]
            insertion = replace
            if insertion and not insertion.endswith("\n") and not following.startswith("\n"):
                insertion += "\n"
            last_replace_start = span_start
            last_replace_end = span_start + len(insertion)
            text = text[:span_start] + insertion + following
            continue

        search_line_count = len(search.split("\n"))
        if search_line_count > MAX_SEARCH_LINES:
            return await _rejected(
                f"REJECTED: block {n_block}: SEARCH is {search_line_count} lines "
                f"(max {MAX_SEARCH_LINES}). Split into one block per logical change — "
                "each targeting a small, unique span inside one region."
            )

        try:
            located = _locate(text, search)
        except _LocateError as exc:
            return await _rejected(f"REJECTED: block {n_block}: {exc.reason}")

        try:
            assert_edit_in_region(text, located, replace, regions)
        except MarkerError as exc:
            return await _rejected(f"REJECTED: block {n_block}: {exc}")

        try:
            warnings.extend(_assert_sketch_conventions(replace))
        except SketchConventionError as exc:
            return await _rejected(f"REJECTED: block {n_block}: {exc}")

        replace_start = text.find(located)
        last_replace_start = replace_start
        last_replace_end = replace_start + len(replace)
        text = text.replace(located, replace, 1)

    try:
        assert_only_regions_changed(original_text, text)
    except MarkerError as exc:
        return await _rejected(f"REJECTED: {exc}")

    path.write_text(text)
    tool_context.state["_edit_count"] = edit_count + len(blocks)
    tool_context.state.pop("_evolve_cache", None)

    n = len(blocks)
    parts = [f"OK: applied {n} block{'s' if n != 1 else ''}"]
    for w in warnings:
        parts.append(f"  (WARNING: {w})")

    parts.append("")
    parts.append("-- lean --")
    report = await _lean_report(tool_context)
    parts.append(report)

    parts.append("")
    parts.append(_echo_context(path.read_text(), last_replace_start, last_replace_end))
    return "\n".join(parts)

async def search_replace_diff(diff: str, tool_context: ToolContext) -> str:

    edit_count = tool_context.state.get("_edit_count", 0) + 1
    tool_context.state["_edit_count"] = edit_count
    if edit_count > MAX_EDITS_PER_EPISODE:
        return f"REJECTED: edit limit reached ({MAX_EDITS_PER_EPISODE} per episode)"

    path = _sketch_path(tool_context)

    marker_err = _check_markers_in_diff(diff)
    if marker_err:
        return f"REJECTED: {marker_err}"

    added = _added_lines_from_diff(diff)
    try:
        warnings = _assert_sketch_conventions(added)
    except SketchConventionError as exc:
        return f"REJECTED: {exc}"

    hunks = _parse_hunks(diff)
    if not hunks:
        return "REJECTED: no @@ hunk headers found in diff"

    regions = _evolve_line_ranges(path, tool_context)
    for hunk_start, hunk_len in hunks:
        if not _hunks_in_regions(hunk_start, hunk_len, regions):
            return "REJECTED: edit falls outside EVOLVE regions — this is frozen code"

    original_text = path.read_text()
    ok, msg = _apply_patch(path, _normalize_diff(diff, path))
    if not ok:
        return f"REJECTED: patch failed: {msg}"

    try:
        assert_only_regions_changed(original_text, path.read_text())
    except MarkerError as exc:
        path.write_text(original_text)
        return f"REJECTED: {exc}"

    tool_context.state.pop("_evolve_cache", None)

    n = len(hunks)
    parts = [f"OK: applied {n} hunk{'s' if n != 1 else ''}"]
    for w in warnings:
        parts.append(f"  (WARNING: {w})")

    parts.append("")
    parts.append("-- lean --")
    parts.append(await _lean_report(tool_context))
    return "\n".join(parts)

def get_search_replace_tool(impl: str | None = None):

    choice = (impl or os.environ.get("NEXUS_SEARCH_REPLACE", "blocks")).strip().lower()
    if choice in ("diff", "unified", "patch"):

        search_replace_diff.__name__ = "search_replace"
        return search_replace_diff
    return search_replace

def _pantograph_pool(ctx: ToolContext) -> object | None:

    return ctx.state.get("_pantograph_pool")

async def _pantograph_check(text: str, server: object) -> tuple[bool, list, list[str]]:

    from pantograph.server import Severity

    from ...common.lean_checker.pantograph_io import split_lean_header

    _, body = split_lean_header(text)
    units = await server.check_compile_async(body, read_header=False)

    diags: list[Diagnostic] = []
    unit_has_error: list[bool] = []
    for u in units:
        has_err = False
        for msg in getattr(u, "messages", []) or []:
            sev = (
                "error"
                if msg.severity == Severity.ERROR
                else "warning"
                if msg.severity == Severity.WARNING
                else "info"
            )
            if sev == "error":
                has_err = True
            pos = getattr(msg, "pos", None)
            line = (pos.line - 1) if pos else 0
            col = pos.column if pos else 0
            diags.append(
                Diagnostic(
                    range=Range(line, col, line, col + 1),
                    severity=sev,
                    message=msg.data.strip(),
                )
            )
        unit_has_error.append(has_err)

    error_goals: list[str] = []
    for has_err, u in zip(unit_has_error, units):
        if not has_err:
            continue
        gs = getattr(u, "goal_state", None)
        if gs is not None and not getattr(gs, "is_solved", False):
            rendered = str(gs).strip()
            if rendered:
                error_goals.append(rendered)

    ok = count_errors(diags) == 0
    return ok, diags, error_goals

_MAX_GOALS_REPORTED = 8
_MAX_GOAL_CHARS = 6000

def _render_goal_block(header: str, goals: list[str]) -> list[str]:

    if not goals:
        return []
    total = len(goals)
    head = header if total <= 1 else f"{header}  [{total} total]"
    out = ["", head]
    budget = _MAX_GOAL_CHARS
    shown = 0
    for i, g in enumerate(goals[:_MAX_GOALS_REPORTED], start=1):
        if len(g) > budget:
            g = g[:budget].rstrip() + "\n  … (truncated)"
        out.append(f"goal {i}/{total}:")
        out.append(g)
        shown = i
        budget -= len(g)
        if budget <= 0:
            break
    if shown < total:
        out.append(
            f"… {total - shown} more goal(s) omitted (goals {shown + 1}–{total})"
        )
    return out

async def _sorry_goal_states(text: str, server: object) -> list[str]:

    from ...common.lean_checker.pantograph_io import split_lean_header

    _, body = split_lean_header(text)
    try:
        targets = await server.load_sorry_async(body)
    except Exception:
        return []

    rendered: list[str] = []
    for tgt in targets:
        gs = getattr(tgt, "goal_state", None)
        if gs is None or getattr(gs, "is_solved", False):
            continue
        rendered.append(str(gs).strip())
    return rendered

async def _lean_report(tool_context: ToolContext) -> str:

    path = _sketch_path(tool_context)
    text = path.read_text()
    sorry_n = count_sorry(text)

    error_goals: list[str] = []
    sorry_goals: list[str] = []
    server: object | None = tool_context.state.get("_pantograph_server")
    pool: object | None = _pantograph_pool(tool_context)

    if server is not None:

        try:
            ok, diags, error_goals = await _pantograph_check(text, server)
        except Exception:
            server = None
            ok, diags = await verify_file(
                path, project_dir=project_dir_from_state(tool_context)
            )
        else:
            if sorry_n > 0:
                sorry_goals = await _sorry_goal_states(text, server)
    elif pool is not None:

        async with pool.lease() as leased:
            if leased is not None:
                try:
                    ok, diags, error_goals = await _pantograph_check(text, leased)
                except Exception:
                    ok, diags = await verify_file(
                        path, project_dir=project_dir_from_state(tool_context)
                    )
                else:
                    if sorry_n > 0:
                        sorry_goals = await _sorry_goal_states(text, leased)
            else:
                ok, diags = await verify_file(
                    path, project_dir=project_dir_from_state(tool_context)
                )
    else:
        ok, diags = await verify_file(
            path, project_dir=project_dir_from_state(tool_context)
        )

    err_n = count_errors(diags)

    tool_context.state["_last_check_errors"] = err_n
    tool_context.state["_last_check_sorry"] = sorry_n

    if ok and sorry_n == 0 and not diags:
        return "SKETCH CLOSED — 0 errors, 0 sorry."

    lines = [f"errors={err_n}  sorry={sorry_n}"]

    if diags:
        lines.append("")
        lines.append("-- diagnostics --")
        for d in diags:
            lines.append(
                f"  L{d.range.start_line + 1}:{d.range.start_col}  "
                f"{d.severity}: {d.message}"
            )

    lines.extend(_render_goal_block("-- goal state at error --", error_goals))

    lines.extend(
        _render_goal_block("-- open goals (at sorry, in source order) --", sorry_goals)
    )
    return "\n".join(lines)

async def check_sketch(tool_context: ToolContext) -> str:

    return await _lean_report(tool_context)

async def report_solved(tool_context: ToolContext) -> str:

    path = _sketch_path(tool_context)
    text = path.read_text()
    sorry_n = count_sorry(text)
    ok, diags = await verify_file(
        path, project_dir=project_dir_from_state(tool_context)
    )
    err_n = count_errors(diags)
    if ok and sorry_n == 0:
        tool_context.escalate = True
        tool_context.state["_nexus_solved"] = True
        return "SOLVED. Loop terminating."
    return (
        f"REJECTED report_solved: errors={err_n}, sorry={sorry_n}. "
        "Keep editing the sketch."
    )
