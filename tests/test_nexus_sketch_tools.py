from __future__ import annotations

import asyncio
from pathlib import Path

import pytest

from miniformalizer.autoformalization.harnesses.nexus.sketch_tools import (
    _lean_report,
    get_search_replace_tool,
    report_solved,
    search_replace,
    search_replace_diff,
)
from miniformalizer.agent_sdk.session import Session, ToolContext

SAMPLE = """\
-- EVOLVE-BLOCK-START
sorry
-- EVOLVE-BLOCK-END
"""

def _ctx_for(path: Path) -> ToolContext:
    session = Session(state={"sketch_path": str(path)})
    return ToolContext(session=session)

def _block(search: str, replace: str) -> str:
    return f"<<<<<<< SEARCH\n{search}\n=======\n{replace}\n>>>>>>> REPLACE"

def test_search_replace_writes_when_in_region(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text(SAMPLE)
    ctx = _ctx_for(sketch)

    out = asyncio.run(search_replace(_block("sorry", "trivial"), tool_context=ctx))
    assert out.startswith("OK:")
    assert sketch.read_text() == SAMPLE.replace("sorry", "trivial")

def test_search_replace_rejects_outside_region(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    text = "-- header\n" + SAMPLE
    sketch.write_text(text)
    ctx = _ctx_for(sketch)

    out = asyncio.run(search_replace(_block("-- header", "-- evil"), tool_context=ctx))
    assert out.startswith("REJECTED")
    assert sketch.read_text() == text

def test_search_replace_whitespace_tolerant(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text(SAMPLE.replace("sorry", "  sorry"))
    ctx = _ctx_for(sketch)

    out = asyncio.run(search_replace(_block("sorry", "trivial"), tool_context=ctx))
    assert out.startswith("OK:")
    assert "trivial" in sketch.read_text()

def test_search_replace_multi_block_atomic(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    text = (
        "-- EVOLVE-BLOCK-START\n"
        "step_a\n"
        "step_b\n"
        "-- EVOLVE-BLOCK-END\n"
        "frozen_tail\n"
    )
    sketch.write_text(text)
    ctx = _ctx_for(sketch)

    edits = _block("step_a", "done_a") + "\n" + _block("frozen_tail", "evil")
    out = asyncio.run(search_replace(edits, tool_context=ctx))
    assert out.startswith("REJECTED")
    assert sketch.read_text() == text

def test_search_replace_multi_block_applies_all(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    text = (
        "-- EVOLVE-BLOCK-START\n"
        "step_a\n"
        "step_b\n"
        "-- EVOLVE-BLOCK-END\n"
    )
    sketch.write_text(text)
    ctx = _ctx_for(sketch)

    edits = _block("step_a", "done_a") + "\n" + _block("step_b", "done_b")
    out = asyncio.run(search_replace(edits, tool_context=ctx))
    assert out.startswith("OK:")
    result = sketch.read_text()
    assert "done_a" in result and "done_b" in result

def test_search_replace_rejects_span_across_multiple_regions(tmp_path: Path):

    sketch = tmp_path / "Sketch.lean"
    text = (
        "-- EVOLVE-BLOCK-START\n"
        "region_one\n"
        "-- EVOLVE-BLOCK-END\n"
        "frozen_middle\n"
        "-- EVOLVE-BLOCK-START\n"
        "region_two\n"
        "-- EVOLVE-BLOCK-END\n"
    )
    sketch.write_text(text)
    ctx = _ctx_for(sketch)

    search = (
        "region_one\n"
        "-- EVOLVE-BLOCK-END\n"
        "frozen_middle\n"
        "-- EVOLVE-BLOCK-START\n"
        "region_two"
    )
    out = asyncio.run(search_replace(_block(search, "merged"), tool_context=ctx))
    assert out.startswith("REJECTED")
    assert sketch.read_text() == text

def test_empty_search_insert_preserves_marker_line(tmp_path: Path):

    sketch = tmp_path / "Sketch.lean"
    sketch.write_text("-- EVOLVE-BLOCK-START\n\n-- EVOLVE-BLOCK-END\n")
    ctx = _ctx_for(sketch)

    out = asyncio.run(search_replace(_block("", "#check answer"), tool_context=ctx))
    assert out.startswith("OK:")
    result = sketch.read_text()
    assert "#check answer\n-- EVOLVE-BLOCK-END" in result

    assert all(
        ln.strip() in ("", "#check answer", "-- EVOLVE-BLOCK-START", "-- EVOLVE-BLOCK-END")
        for ln in result.splitlines()
    )

def test_marker_merge_is_rejected_not_written():

    from miniformalizer.autoformalization.harnesses.nexus.markers import (
        MarkerError,
        assert_markers_line_isolated,
    )

    assert_markers_line_isolated(
        "-- EVOLVE-BLOCK-START\n#check answer\n-- EVOLVE-BLOCK-END\n"
    )
    with pytest.raises(MarkerError):
        assert_markers_line_isolated(
            "-- EVOLVE-BLOCK-START\n#check answer-- EVOLVE-BLOCK-END\n"
        )

def test_diff_path_cannot_edit_frozen_via_patch_fuzz(tmp_path: Path):

    sketch = tmp_path / "Sketch.lean"
    text = (
        "-- EVOLVE-BLOCK-START\n"
        "aaa\n"
        "-- EVOLVE-BLOCK-END\n"
        "FROZEN_SECRET\n"
        "tail\n"
    )
    sketch.write_text(text)
    ctx = _ctx_for(sketch)

    diff = "@@ -2,1 +2,1 @@\n-FROZEN_SECRET\n+HACKED\n"
    out = asyncio.run(search_replace_diff(diff, tool_context=ctx))
    assert out.startswith("REJECTED")
    assert sketch.read_text() == text

def test_search_replace_ambiguous_match(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text(
        "-- EVOLVE-BLOCK-START\nsorry\nsorry\n-- EVOLVE-BLOCK-END\n"
    )
    ctx = _ctx_for(sketch)

    out = asyncio.run(search_replace(_block("sorry", "trivial"), tool_context=ctx))
    assert out.startswith("REJECTED")
    assert "exactly once" in out

def test_region_echo_is_line_numbered_without_truncation_marker(tmp_path: Path):

    from miniformalizer.autoformalization.harnesses.nexus.sketch_tools import (
        _REGION_ECHO_MAX_LINES,
        _format_regions,
    )
    from miniformalizer.autoformalization.harnesses.nexus.markers import parse_regions

    n = _REGION_ECHO_MAX_LINES + 50
    body = "\n".join(f"step{i}" for i in range(n))
    text = f"-- EVOLVE-BLOCK-START\n{body}\n-- EVOLVE-BLOCK-END\n"
    echo = _format_regions(text, parse_regions(text))

    assert "... (truncated)" not in echo
    assert "omitted" in echo

    assert "2| step0" in echo

def test_locate_tolerates_copied_line_number_prefix(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text("-- EVOLVE-BLOCK-START\nstep_a\nstep_b\n-- EVOLVE-BLOCK-END\n")
    ctx = _ctx_for(sketch)

    out = asyncio.run(search_replace(_block(" 2| step_a", "done"), tool_context=ctx))
    assert out.startswith("OK:")
    assert "done" in sketch.read_text()

def test_locate_tolerates_trailing_truncation_marker(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text("-- EVOLVE-BLOCK-START\nstep_a\nstep_b\n-- EVOLVE-BLOCK-END\n")
    ctx = _ctx_for(sketch)

    out = asyncio.run(
        search_replace(_block("step_a\n... (truncated)", "done"), tool_context=ctx)
    )
    assert out.startswith("OK:")
    assert "done" in sketch.read_text()

@pytest.mark.parametrize(
    "edits",
    [

        [_block("sorry", "trivial")],

        [{"search": "sorry", "replace": "trivial"}],

        {"search": "sorry", "replace": "trivial"},
    ],
)
def test_search_replace_rejects_non_string_edits(tmp_path: Path, edits):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text(SAMPLE)
    ctx = _ctx_for(sketch)

    out = asyncio.run(search_replace(edits, tool_context=ctx))
    assert out.startswith("REJECTED")
    assert "SINGLE string" in out
    assert sketch.read_text() == SAMPLE

def test_get_search_replace_tool_selector():
    blocks = get_search_replace_tool("blocks")
    assert blocks is search_replace
    diff = get_search_replace_tool("diff")
    assert diff is search_replace_diff

    assert blocks.__name__ == "search_replace"
    assert diff.__name__ == "search_replace"

def test_report_solved_rejects_if_sorry_remains(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text(SAMPLE)
    ctx = _ctx_for(sketch)

    out = asyncio.run(report_solved(tool_context=ctx))
    assert out.startswith("REJECTED")
    assert ctx.escalate is False

def test_search_replace_missing_sketch_path():
    session = Session()
    ctx = ToolContext(session=session)
    with pytest.raises(RuntimeError, match="sketch_path"):
        asyncio.run(search_replace(_block("a", "b"), tool_context=ctx))

class _FakeGoalState:


    def __init__(self, rendered: str, solved: bool = False) -> None:
        self._rendered = rendered
        self.is_solved = solved

    def __str__(self) -> str:
        return self._rendered

class _FakeTarget:
    def __init__(self, goal_state: _FakeGoalState) -> None:
        self.goal_state = goal_state

class _FakeMessage:
    def __init__(self, data: str, severity) -> None:
        self.data = data
        self.severity = severity
        self.pos = None

class _FakeUnit:
    def __init__(self, messages=None, goal_state=None) -> None:
        self.messages = messages or []
        self.goal_state = goal_state

class _FakeServer:


    def __init__(self, goals: list[str], error_units=None) -> None:
        self._goals = goals
        self._error_units = error_units or []

    async def check_compile_async(self, body, read_header=False):
        return list(self._error_units)

    async def load_sorry_async(self, body, *a, **k):
        return [_FakeTarget(_FakeGoalState(g)) for g in self._goals]

def test_lean_report_includes_goal_states_at_sorry(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text(SAMPLE)
    ctx = _ctx_for(sketch)
    ctx.state["_pantograph_server"] = _FakeServer(["n : ℕ\n⊢ n + 0 = n"])

    out = asyncio.run(_lean_report(ctx))

    assert "errors=0  sorry=1" in out
    assert "-- open goals (at sorry, in source order) --" in out
    assert "⊢ n + 0 = n" in out
    assert "goal 1/1:" in out

    assert ctx.state["_last_check_sorry"] == 1
    assert ctx.state["_last_check_errors"] == 0

def test_lean_report_surfaces_info_messages(tmp_path: Path):
    from pantograph.server import Severity

    sketch = tmp_path / "Sketch.lean"
    sketch.write_text("-- EVOLVE-BLOCK-START\n#check Nat\n-- EVOLVE-BLOCK-END\n")
    ctx = _ctx_for(sketch)
    info_unit = _FakeUnit(
        messages=[_FakeMessage("Nat : Type", Severity.INFORMATION)]
    )
    ctx.state["_pantograph_server"] = _FakeServer([], error_units=[info_unit])

    out = asyncio.run(_lean_report(ctx))

    assert "errors=0  sorry=0" in out
    assert "-- diagnostics --" in out
    assert "info: Nat : Type" in out
    assert ctx.state["_last_check_errors"] == 0

def test_lean_report_flags_omitted_goals_beyond_cap(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text(SAMPLE)
    ctx = _ctx_for(sketch)

    ctx.state["_pantograph_server"] = _FakeServer(
        [f"⊢ goal_{k}" for k in range(12)]
    )

    out = asyncio.run(_lean_report(ctx))

    assert "[12 total]" in out
    assert "goal 1/12:" in out
    assert "goal 8/12:" in out
    assert "goal 9/12:" not in out
    assert "4 more goal(s) omitted" in out
    assert "goals 9–12" in out

def test_lean_report_surfaces_goal_state_at_error(tmp_path: Path):
    from pantograph.server import Severity

    sketch = tmp_path / "Sketch.lean"
    sketch.write_text("-- EVOLVE-BLOCK-START\nexact foo\n-- EVOLVE-BLOCK-END\n")
    ctx = _ctx_for(sketch)
    err_unit = _FakeUnit(
        messages=[_FakeMessage("type mismatch", Severity.ERROR)],
        goal_state=_FakeGoalState("a : Nat\n⊢ a = a"),
    )
    ctx.state["_pantograph_server"] = _FakeServer([], error_units=[err_unit])

    out = asyncio.run(_lean_report(ctx))

    assert "errors=1" in out
    assert "-- diagnostics --" in out
    assert "type mismatch" in out
    assert "-- goal state at error --" in out
    assert "⊢ a = a" in out

def test_lean_report_no_error_goal_section_when_goal_state_none(tmp_path: Path):
    from pantograph.server import Severity

    sketch = tmp_path / "Sketch.lean"
    sketch.write_text("-- EVOLVE-BLOCK-START\nexact foo\n-- EVOLVE-BLOCK-END\n")
    ctx = _ctx_for(sketch)

    err_unit = _FakeUnit(
        messages=[_FakeMessage("unsolved goals\n⊢ p", Severity.ERROR)],
        goal_state=None,
    )
    ctx.state["_pantograph_server"] = _FakeServer([], error_units=[err_unit])

    out = asyncio.run(_lean_report(ctx))

    assert "errors=1" in out
    assert "-- goal state at error --" not in out

def test_lean_report_no_goal_section_when_no_sorry(tmp_path: Path):
    sketch = tmp_path / "Sketch.lean"
    sketch.write_text("-- EVOLVE-BLOCK-START\ntrivial\n-- EVOLVE-BLOCK-END\n")
    ctx = _ctx_for(sketch)
    ctx.state["_pantograph_server"] = _FakeServer([])

    out = asyncio.run(_lean_report(ctx))

    assert out.startswith("SKETCH CLOSED")
    assert "open goals" not in out
