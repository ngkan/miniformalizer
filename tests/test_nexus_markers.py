from __future__ import annotations

import pytest

from miniformalizer.autoformalization.harnesses.nexus.markers import (
    MarkerError,
    assert_edit_in_region,
    parse_regions,
)

SAMPLE = """\
import Mathlib

theorem target : 1 + 1 = 2 := by
  -- EVOLVE-BLOCK-START
  sorry
  -- EVOLVE-BLOCK-END

def answer :=
  -- EVOLVE-VALUE-START
  0
  -- EVOLVE-VALUE-END
"""

def test_parse_two_regions():
    regions = parse_regions(SAMPLE)
    assert len(regions) == 2
    assert regions[0].kind == "block"
    assert regions[1].kind == "value"
    body_block = SAMPLE[regions[0].start : regions[0].end]
    body_value = SAMPLE[regions[1].start : regions[1].end]
    assert "sorry" in body_block
    assert body_value.strip() == "0"

def test_no_regions_rejected():
    with pytest.raises(MarkerError):
        parse_regions("theorem t : True := trivial\n")

def test_unclosed_marker_rejected():
    bad = "-- EVOLVE-BLOCK-START\nsorry\n"
    with pytest.raises(MarkerError):
        parse_regions(bad)

def test_nested_marker_rejected():
    bad = """\
-- EVOLVE-BLOCK-START
-- EVOLVE-VALUE-START
x
-- EVOLVE-VALUE-END
-- EVOLVE-BLOCK-END
"""
    with pytest.raises(MarkerError):
        parse_regions(bad)

def test_edit_inside_block_ok():
    regions = parse_regions(SAMPLE)
    assert_edit_in_region(SAMPLE, "sorry", "trivial", regions)

def test_edit_outside_region_rejected():
    regions = parse_regions(SAMPLE)
    with pytest.raises(MarkerError, match="falls entirely outside"):
        assert_edit_in_region(SAMPLE, "import Mathlib", "import Lean", regions)

def test_edit_straddling_region_boundary_rejected():
    text = """\
prelude
-- EVOLVE-BLOCK-START
sorry
-- EVOLVE-BLOCK-END
trailing
"""
    regions = parse_regions(text)

    with pytest.raises(MarkerError, match="must not contain the marker line"):
        assert_edit_in_region(
            text,
            "sorry\n-- EVOLVE-BLOCK-END",
            "trivial\n-- EVOLVE-BLOCK-END",
            regions,
        )

def test_edit_injecting_marker_rejected():
    regions = parse_regions(SAMPLE)
    with pytest.raises(MarkerError, match="must not contain the marker line"):
        assert_edit_in_region(
            SAMPLE,
            "sorry",
            "sorry\n-- EVOLVE-BLOCK-END\n",
            regions,
        )

def test_ambiguous_match_rejected():
    text = """\
-- EVOLVE-BLOCK-START
sorry
sorry
-- EVOLVE-BLOCK-END
"""
    regions = parse_regions(text)
    with pytest.raises(MarkerError, match="appears 2x"):
        assert_edit_in_region(text, "sorry", "trivial", regions)

def test_missing_old_string_rejected():
    regions = parse_regions(SAMPLE)
    with pytest.raises(MarkerError, match="not found"):
        assert_edit_in_region(SAMPLE, "nonexistent", "x", regions)
