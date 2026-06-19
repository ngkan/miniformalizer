from __future__ import annotations

import tempfile
from pathlib import Path
from textwrap import dedent

import pytest

from miniformalizer.schema.dataset_record import DatasetRecord
from miniformalizer.schema.shared import Context
from miniformalizer.autoformalization.harnesses.m2f.stage1.compiler import (
    Stage1Config,
    Stage1Result,
    _improved_over,
    _initial_scope,
    _repair_prompt,
)
from miniformalizer.autoformalization.harnesses.m2f.stage1.target_file import target_file
from miniformalizer.autoformalization.common.lean_diagnostics import Diagnostic, Range

def _item(
    index: int = 0,
    label: str = "Lemma 1.1",
    chapter_number: int | None = None,
    section_number: str | None = None,
) -> DatasetRecord:
    return DatasetRecord(
        index=index,
        label=label,
        env="lemma",
        context=Context(chapter_number=chapter_number, section_number=section_number),
    )

def test_target_file_chapter_and_section():
    item = _item(chapter_number=3, section_number="5")
    p = target_file(item, Path("/tmp/proj"))
    assert p == Path("/tmp/proj/Chap03/section05.lean")

def test_target_file_chapter_only():
    item = _item(chapter_number=2, section_number=None)
    p = target_file(item, Path("/tmp/proj"))
    assert p == Path("/tmp/proj/Chap02.lean")

def test_target_file_section_only():
    item = _item(chapter_number=None, section_number="7")
    p = target_file(item, Path("/tmp/proj"))
    assert p == Path("/tmp/proj/section07.lean")

def test_target_file_no_context():
    item = _item(chapter_number=None, section_number=None)
    p = target_file(item, Path("/tmp/proj"))
    assert p == Path("/tmp/proj/Main.lean")

def test_target_file_creates_parent_dir():
    with tempfile.TemporaryDirectory() as tmp:
        item = _item(chapter_number=1, section_number="2")
        p = target_file(item, Path(tmp))
        assert p.parent.exists()
        assert p.parent.is_dir()

def test_repair_prompt_includes_scope_and_diagnostics():
    diags = [
        Diagnostic(Range(4, 0, 4, 12), "error", "type mismatch: expected Nat, got String"),
        Diagnostic(Range(7, 5, 7, 10), "warning", "unused variable x"),
    ]
    prompt = _repair_prompt("file content here", diags, Range(3, 0, 10, 0))
    assert "3-10" in prompt
    assert "type mismatch" in prompt
    assert "unused variable x" in prompt
    assert "file content here" in prompt

def test_repair_prompt_empty_diagnostics():
    prompt = _repair_prompt("some content", [], Range(0, 0, 5, 0))
    assert "(none)" in prompt
    assert "some content" in prompt

def test_initial_scope_nonexistent_file():
    r = _initial_scope(Path("/tmp/__does_not_exist__.lean"))
    assert r == Range(0, 0, 0, 0)

def test_initial_scope_covers_from_header_to_eof():
    text = dedent("""\
        import Mathlib
        open Real

        /-- Previous theorem -/
        theorem foo : 1 + 1 = 2 := by rfl

        /-- New skeleton (appended by GenSkeleton) -/
        theorem bar : 2 + 2 = 4 :=\\
        """)
    with tempfile.NamedTemporaryFile(
        suffix=".lean", mode="w", delete=False
    ) as tf:
        tf.write(text)
        tf.flush()
        r = _initial_scope(Path(tf.name))

    assert r.start_line >= 0

    assert r.end_line == len(text.splitlines())

def _d(line: int, severity: str = "error") -> Diagnostic:
    return Diagnostic(Range(line, 0, line, 1), severity, f"msg{line}")

def test_improved_over_fewer_total_errors():
    old = [_d(1), _d(2), _d(3)]
    new = [_d(1)]
    assert _improved_over(old, new, Range(0, 0, 10, 0)) is True

def test_improved_over_same_total_fewer_local():
    old = [_d(1), _d(2), _d(10)]
    new = [_d(1), _d(10)]

    scope = Range(0, 0, 5, 0)
    assert _improved_over(old, new, scope) is True

def test_improved_over_same_total_same_local_reject():
    old = [_d(1), _d(5)]
    new = [_d(1), _d(8)]
    scope = Range(0, 0, 3, 0)
    assert _improved_over(old, new, scope) is False

def test_improved_over_more_errors_reject():
    old = [_d(1)]
    new = [_d(1), _d(2)]
    assert _improved_over(old, new, Range(0, 0, 10, 0)) is False

def test_improved_over_warnings_not_counted():

    old = [_d(1, "error"), _d(2, "warning")]
    new = [_d(1, "error")]
    scope = Range(0, 0, 3, 0)
    assert _improved_over(old, new, scope) is False

def test_config_defaults():
    cfg = Stage1Config()
    assert cfg.per_item_budget == 3
    assert cfg.llm_model is None
    assert cfg.project_timeout == 120.0
    assert cfg.resume is True

def test_result_properties():
    result = Stage1Result(
        project_dir=Path("/tmp/proj"),
        items_processed=10,
        items_compiled=8,
        repair_attempts=[0, 1, 2, 3, 0, 2, 1, 2],
        total_verifier_calls=25,
        total_oracle_calls=15,
        provenance={0: "Lemma 1.1", 1: "Thm 1.2"},
    )
    assert result.scc == 0.8
    assert result.arr == sum([0, 1, 2, 3, 0, 2, 1, 2]) / 8
    assert result.pb is False

def test_result_scc_zero_items():
    result = Stage1Result(
        project_dir=Path("/tmp/proj"),
        items_processed=0,
        items_compiled=0,
        repair_attempts=[],
        total_verifier_calls=0,
        total_oracle_calls=0,
    )
    assert result.scc == 0.0

def test_result_arr_empty_repairs():
    result = Stage1Result(
        project_dir=Path("/tmp/proj"),
        items_processed=5,
        items_compiled=0,
        repair_attempts=[],
        total_verifier_calls=10,
        total_oracle_calls=5,
    )
    assert result.arr == 0.0

def test_result_pb_true_when_all_compiled():
    result = Stage1Result(
        project_dir=Path("/tmp/proj"),
        items_processed=3,
        items_compiled=3,
        repair_attempts=[0, 1, 0],
        total_verifier_calls=5,
        total_oracle_calls=3,
    )
    assert result.pb is True
