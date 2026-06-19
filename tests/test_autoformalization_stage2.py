from __future__ import annotations

import tempfile
from pathlib import Path
from textwrap import dedent

import pytest

from miniformalizer.schema.dataset_record import DatasetRecord
from miniformalizer.schema.shared import Context
from miniformalizer.autoformalization.harnesses.m2f.stage2.goal_state import (
    build_goal_prompt,
    locate_target_hole,
)
from miniformalizer.autoformalization.harnesses.m2f.stage2.repair import (
    Stage2Config,
    Stage2Result,
    _error_fix_prompt,
    _improved_over_stage2,
    _is_clean,
    _plan_prompt,
    _select_error,
    _write_prompt,
)
from miniformalizer.autoformalization.common.lean_diagnostics import Diagnostic, Range
from miniformalizer.tools.splitter import split_if_large_and_resolve

def _make_item(index: int = 0, label: str = "Lemma 1.1") -> DatasetRecord:
    return DatasetRecord(index=index, label=label, env="lemma", content="test")

def test_split_if_large_under_limit_returns_original():
    with tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False) as tf:
        tf.write("theorem foo : 1 + 1 = 2 := by rfl\n")
        tf.flush()
        result = split_if_large_and_resolve(Path(tf.name), "foo", max_lines=50)
    assert result == Path(tf.name)

def test_split_if_large_no_decl_boundaries_returns_original():

    text = "\n".join(f"-- comment {i}" for i in range(500))
    with tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False) as tf:
        tf.write(text)
        tf.flush()
        result = split_if_large_and_resolve(Path(tf.name), "Lemma 1.1", max_lines=10)
    assert result == Path(tf.name)

def test_split_if_large_splits_and_locates_target():

    decls = [f"theorem t{i} : Nat := by rfl" for i in range(20)]
    text = "import Mathlib\n\n" + "\n\n".join(decls) + "\n"
    with tempfile.TemporaryDirectory() as tmp:
        fp = Path(tmp) / "Big.lean"
        fp.write_text(text)

        result = split_if_large_and_resolve(fp, "t15", max_lines=15)
        assert result != fp
        assert "t15" in result.read_text()

        assert "import Big_part" in fp.read_text()

def test_split_if_large_preserves_namespace():
    decls = [f"theorem u{i} : Nat := by rfl" for i in range(20)]
    text = "import Mathlib\nopen Nat\n\nnamespace Foo\n\n" + "\n\n".join(decls) + "\n\nend Foo\n"
    with tempfile.TemporaryDirectory() as tmp:
        fp = Path(tmp) / "NS.lean"
        fp.write_text(text)
        result = split_if_large_and_resolve(fp, "u5", max_lines=15)
        content = result.read_text()
        assert "namespace Foo" in content
        assert "end Foo" in content
        assert "open Nat" in content

LEAN_WITH_LABEL = dedent("""\
    import Mathlib

    /-- Lemma 1.1: a simple identity -/
    theorem foo : 1 + 1 = 2 := by
      sorry

    /-- Theorem 2.3: another -/
    theorem bar : 2 + 2 = 4 := by
      ring
""")

def test_locate_target_hole_finds_sorry():
    with tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False) as tf:
        tf.write(LEAN_WITH_LABEL)
        tf.flush()
        fp = Path(tf.name)
        hole = locate_target_hole(fp, "Lemma 1.1")
    assert hole is not None
    start, end = hole
    lines = LEAN_WITH_LABEL.splitlines()
    assert "sorry" in lines[start]

def test_locate_target_hole_none_when_no_sorry():
    text = dedent("""\
        /-- Lemma 1.1: done -/
        theorem foo : 1 + 1 = 2 := by rfl
    """)
    with tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False) as tf:
        tf.write(text)
        tf.flush()
        hole = locate_target_hole(Path(tf.name), "Lemma 1.1")
    assert hole is None

def test_locate_target_hole_none_when_label_not_found():
    with tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False) as tf:
        tf.write(LEAN_WITH_LABEL)
        tf.flush()
        hole = locate_target_hole(Path(tf.name), "Nonexistent Lemma")
    assert hole is None

def test_build_goal_prompt():
    with tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False) as tf:
        tf.write(LEAN_WITH_LABEL)
        tf.flush()
        fp = Path(tf.name)
        prompt = build_goal_prompt(fp, "Lemma 1.1")
    assert "Goal context" in prompt
    assert "sorry" in prompt

def test_build_goal_prompt_empty_when_no_hole():
    text = dedent("""\
        /-- Lemma 1.1: done -/
        theorem foo : 1 + 1 = 2 := by rfl
    """)
    with tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False) as tf:
        tf.write(text)
        tf.flush()
        prompt = build_goal_prompt(Path(tf.name), "Lemma 1.1")
    assert prompt == ""

def _d(line: int, severity: str = "error") -> Diagnostic:
    return Diagnostic(Range(line, 0, line, 1), severity, f"msg{line}")

def test_select_error_picks_first_error():
    diags = [
        Diagnostic(Range(5, 0, 5, 1), "warning", "unused"),
        _d(2),
        _d(3),
    ]
    selected = _select_error(diags)
    assert selected is not None
    assert selected.message == "msg2"

def test_select_error_returns_none_when_no_errors():
    diags = [Diagnostic(Range(0, 0, 0, 1), "warning", "w")]
    assert _select_error(diags) is None

def test_improved_over_stage2_fewer_errors():

    old = [_d(1), _d(2)]
    new = [_d(1)]
    assert _improved_over_stage2(old, new, "sorry\nsorry\nsorry", "sorry\n") is True

def test_improved_over_stage2_same_errors_fewer_holes():
    old = [_d(1)]
    new = [_d(1)]

    assert _improved_over_stage2(old, new, "sorry\nsorry\nsorry", "sorry\n") is True

def test_improved_over_stage2_same_errors_same_holes_reject():
    old = [_d(1)]
    new = [_d(1)]
    assert _improved_over_stage2(old, new, "sorry\nsorry", "sorry\nsorry") is False

def test_improved_over_stage2_more_errors_reject():
    old = [_d(1)]
    new = [_d(1), _d(2)]
    assert _improved_over_stage2(old, new, "sorry", "sorry") is False

def test_is_clean():
    assert _is_clean([], "theorem foo := by rfl") is True
    assert _is_clean([_d(1)], "theorem foo := by rfl") is False
    assert _is_clean([], "theorem foo := by sorry") is False

def test_error_fix_prompt_includes_error_info():
    d = Diagnostic(Range(3, 5, 3, 10), "error", "type mismatch")
    prompt = _error_fix_prompt("file content", d)
    assert "line 3:5" in prompt
    assert "type mismatch" in prompt
    assert "file content" in prompt

def test_plan_prompt_includes_item_and_goal():
    item = DatasetRecord(
        index=0, label="Lemma 1.1", env="lemma",
        content="If x > 0 then x^2 > 0.",
    )
    prompt = _plan_prompt(
        item, Path("/tmp/test.lean"), "## Goal context\nsome goal", None,
    )
    assert "Lemma 1.1" in prompt
    assert "If x > 0 then x^2 > 0" in prompt
    assert "some goal" in prompt
    assert "/tmp/test.lean" in prompt

def test_plan_prompt_replan_includes_prior():
    item = DatasetRecord(
        index=0, label="Thm 1.0", env="theorem",
        content="P implies Q.",
    )
    prompt = _plan_prompt(
        item, Path("/tmp/t.lean"), "", "old plan text",
    )
    assert "Prior plan" in prompt
    assert "old plan text" in prompt
    assert "Revise your strategy" in prompt

def test_write_prompt_includes_plan_and_rules():
    item = DatasetRecord(
        index=0, label="Thm 1.0", env="theorem",
        content="P or not P.",
    )
    prompt = _write_prompt(
        item, Path("/tmp/t.lean"), "1. Use em", "## Goal context\ngoal",
    )
    assert "P or not P" in prompt
    assert "1. Use em" in prompt
    assert "goal" in prompt
    assert "Do NOT modify the declaration signature" in prompt

def test_config_defaults():
    cfg = Stage2Config()
    assert cfg.total_budget == 12
    assert cfg.max_plans == 3
    assert cfg.max_writes_per_plan == 3
    assert cfg.llm_model is None
    assert cfg.split_threshold == 300

def test_result_properties():
    result = Stage2Result(
        project_dir=Path("/tmp/proj"),
        items_processed=10,
        items_repaired=7,
        total_attempts=[3, 5, 2, 8, 1, 4, 6],
        total_verifier_calls=50,
        total_oracle_calls=30,
    )
    assert result.psr == 0.7
    assert result.average_attempts == sum([3, 5, 2, 8, 1, 4, 6]) / 7

def test_result_psr_zero_items():
    result = Stage2Result(
        project_dir=Path("/tmp/proj"),
        items_processed=0,
        items_repaired=0,
        total_attempts=[],
        total_verifier_calls=0,
        total_oracle_calls=0,
    )
    assert result.psr == 0.0
    assert result.average_attempts == 0.0

def test_stage2_agents_available():

    from miniformalizer.autoformalization.harnesses.m2f.agents.proof_planner import (
        build_proof_planner,
    )
    from miniformalizer.autoformalization.harnesses.m2f.agents.proof_writer import (
        build_proof_writer,
    )
    from miniformalizer.autoformalization.harnesses.m2f.agents.error_fixer import (
        build_error_fixer,
    )
    assert callable(build_proof_planner)
    assert callable(build_proof_writer)
    assert callable(build_error_fixer)
