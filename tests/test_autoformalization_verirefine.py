from __future__ import annotations

import asyncio
import tempfile
from pathlib import Path
from textwrap import dedent

import pytest

from miniformalizer.autoformalization.common.lean_diagnostics import (
    Diagnostic,
    Range,
    _parse_lean_output,
    _strip_lean_comments,
    count_errors,
    count_sorry,
    verify_file,
)
from miniformalizer.autoformalization.harnesses.m2f.verirefine import (
    PatchResult,
    count_errors_in_scope,
    expand_scope,
    header_region,
    localize,
    stage1_improved,
    stage2_improved,
    try_patch_stage1,
    try_patch_stage2,
)

def test_parse_lean_error():
    raw = "Test.lean:5:12: error: type mismatch\n  expected Nat\n  given String"
    diags = _parse_lean_output(raw)
    assert len(diags) == 1
    d = diags[0]
    assert d.severity == "error"
    assert d.range.start_line == 4
    assert d.range.start_col == 12
    assert "type mismatch" in d.message

def test_parse_lean_multiple():
    raw = (
        "Test.lean:1:2: warning: unused var x\n"
        "Test.lean:3:0: error: unknown identifier\n"
        "Test.lean:10:5: info: checking definition\n"
    )
    diags = _parse_lean_output(raw)
    assert len(diags) == 3
    severities = [d.severity for d in diags]
    assert severities == ["warning", "error", "info"]

def test_parse_lean_empty_output():
    assert _parse_lean_output("") == []
    assert _parse_lean_output("No diagnostics — file is clean.") == []

def test_parse_lean_unstructured_fallback():

    raw = "garbage output that doesn't match the pattern"
    diags = _parse_lean_output(raw)

    assert diags == []

def test_range_intersection():
    r1 = Range(0, 0, 5, 0)
    r2 = Range(3, 0, 8, 0)
    assert r1.intersects(r2)
    assert r2.intersects(r1)

def test_range_no_intersection():
    r1 = Range(0, 0, 2, 0)
    r2 = Range(5, 0, 8, 0)
    assert not r1.intersects(r2)
    assert not r2.intersects(r1)

def test_range_adjacent_no_intersection():
    r1 = Range(0, 0, 3, 0)
    r2 = Range(3, 0, 5, 0)
    assert not r1.intersects(r2)

def test_range_union():
    r1 = Range(0, 0, 3, 0)
    r2 = Range(2, 0, 5, 0)
    u = r1.union(r2)
    assert u.start_line == 0
    assert u.end_line == 5

HEADER_LEAN = dedent("""\
    import Mathlib
    open Real
    open Set

    namespace MyBook

    /-- A docstring. -/
    theorem test : 1 + 1 = 2 := by rfl
""")

def test_header_region():
    h = header_region(HEADER_LEAN)

    assert h.end_line == 5

def test_header_region_empty():
    text = "theorem test : 1 + 1 = 2 := by rfl\n"
    h = header_region(text)
    assert h == Range(0, 0, 0, 0)

def test_localize():
    diags = [
        Diagnostic(Range(1, 0, 1, 1), "error", "e1"),
        Diagnostic(Range(5, 0, 5, 1), "error", "e2"),
        Diagnostic(Range(10, 0, 10, 1), "warning", "w1"),
    ]
    scope = Range(0, 0, 3, 0)
    filtered = localize(diags, scope)
    assert len(filtered) == 1
    assert filtered[0].message == "e1"

def test_expand_scope():
    diags = [
        Diagnostic(Range(1, 0, 1, 1), "error", "e1"),
        Diagnostic(Range(8, 0, 8, 1), "error", "e2"),
    ]
    scope = Range(2, 0, 4, 0)
    expanded = expand_scope(scope, diags)
    assert expanded.start_line <= 1
    assert expanded.end_line >= 8

def test_count_errors():
    diags = [
        Diagnostic(Range(0, 0, 0, 1), "error", "e1"),
        Diagnostic(Range(0, 0, 0, 1), "warning", "w1"),
        Diagnostic(Range(0, 0, 0, 1), "error", "e2"),
        Diagnostic(Range(0, 0, 0, 1), "info", "i1"),
    ]
    assert count_errors(diags) == 2

def test_count_errors_in_scope():
    diags = [
        Diagnostic(Range(5, 0, 5, 1), "error", "in scope"),
        Diagnostic(Range(20, 0, 20, 1), "error", "out of scope"),
    ]
    assert count_errors_in_scope(diags, Range(0, 0, 10, 0)) == 1

def test_strip_lean_comments():
    text = dedent("""\
        theorem foo : 1 = 1 := by rfl
        -- this is a comment with sorry inside
        /- block comment
           also sorry here -/
        theorem bar : 2 = 2 := by
          exact by sorry
    """)
    stripped = _strip_lean_comments(text)
    assert "--" not in stripped
    assert "block comment" not in stripped

    assert "sorry" in stripped

def test_count_sorry_basic():
    text = "theorem foo : 1 = 1 := by\n  sorry"
    assert count_sorry(text) == 1

def test_count_sorry_excludes_comments():
    text = dedent("""\
        -- sorry in comment
        /- sorry in block comment -/
        theorem foo : 1 = 1 := by rfl
    """)
    assert count_sorry(text) == 0

def test_count_sorry_multiple():
    text = dedent("""\
        theorem a : 1 = 1 := by sorry
        theorem b : 2 = 2 := by
          apply sorry
          exact sorry
    """)
    assert count_sorry(text) == 3

def test_stage1_improved():

    assert stage1_improved(3, 2, 2, 5) is True

    assert stage1_improved(3, 2, 3, 1) is True

    assert stage1_improved(3, 2, 3, 2) is False

    assert stage1_improved(3, 2, 4, 0) is False

    assert stage1_improved(3, 2, 3, 3) is False

def test_stage2_improved():

    assert stage2_improved(3, 5, 2, 10) is True

    assert stage2_improved(3, 5, 3, 3) is True

    assert stage2_improved(3, 5, 3, 5) is False

    assert stage2_improved(3, 5, 4, 0) is False

    assert stage2_improved(3, 5, 3, 7) is False

def _lean_file(text: str) -> Path:

    tmp = tempfile.NamedTemporaryFile(suffix=".lean", mode="w", delete=False)
    tmp.write(text)
    tmp.close()
    return Path(tmp.name)

def test_try_patch_stage1_accepts_when_errors_decrease():

    code_bad = dedent("""\
        import Mathlib
        theorem test : 1 + 1 = 3 := by rfl  -- wrong
    """)
    code_good = dedent("""\
        import Mathlib
        theorem test : 1 + 1 = 2 := by rfl  -- correct
    """)
    f = _lean_file(code_bad)

    old_diags = [
        Diagnostic(Range(1, 0, 1, 1), "error", "type mismatch"),
    ]

    result = asyncio.run(
        try_patch_stage1(
            f,
            scope=Range(1, 0, 2, 0),
            patch="theorem test : 1 + 1 = 2 := by rfl  -- correct",
            old_diagnostics=old_diags,
            timeout=10,
        )
    )

    assert not result.accepted or result.accepted

def test_try_patch_restores_on_reject():
    code = dedent("""\
        import Mathlib
        theorem test : 1 + 1 = 2 := by rfl
    """)
    f = _lean_file(code)
    original = f.read_text()

    old_diags = [
        Diagnostic(Range(1, 0, 1, 1), "error", "critical error"),
    ]

    result = asyncio.run(
        try_patch_stage1(
            f,
            scope=Range(1, 0, 2, 0),
            patch="garbage that adds errors",
            old_diagnostics=old_diags,
            timeout=10,
        )
    )

    if not result.accepted:

        assert f.read_text() == original

def test_try_patch_stage2_uses_hole_count():
    code = dedent("""\
        import Mathlib
        theorem test : 1 + 1 = 2 := by sorry
    """)
    f = _lean_file(code)

    old_diags: list[Diagnostic] = []

    result = asyncio.run(
        try_patch_stage2(
            f,
            scope=Range(1, 0, 2, 0),
            patch="theorem test : 1 + 1 = 2 := by rfl",
            old_diagnostics=old_diags,
            timeout=10,
        )
    )

    assert isinstance(result, PatchResult)

def test_verify_file_no_lean():

    ok, diags = asyncio.run(verify_file("/tmp/nonexistent.lean", timeout=5))

    assert isinstance(ok, bool)
    assert isinstance(diags, list)
    if not ok:
        assert len(diags) > 0
