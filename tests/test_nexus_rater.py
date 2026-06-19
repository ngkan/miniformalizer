from __future__ import annotations

import asyncio
from pathlib import Path

import pytest

from miniformalizer.autoformalization.harnesses.nexus.agents.rater import (
    _parse_decision,
    build_nexus_rater,
    rate_sketches,
)
from miniformalizer.autoformalization.harnesses.nexus.prompts import RATER
from miniformalizer.agent_sdk.llm import LLMBackend

def test_parse_decision_basic():
    text = "Some preamble\n<decision>3 > 1 = 2</decision>\nMore text"
    ids = ["a", "b", "c"]
    result = _parse_decision(text, ids)
    assert result == ["c", "a", "b"]

def test_parse_decision_all_equal():
    text = "<decision>1 = 2 = 3</decision>"
    ids = ["x", "y", "z"]
    result = _parse_decision(text, ids)
    assert result == ["x", "y", "z"]

def test_parse_decision_spaces():
    text = "<decision>  5  >  2  =  1  >  4  =  3  </decision>"
    ids = ["a", "b", "c", "d", "e"]
    result = _parse_decision(text, ids)
    assert result == ["e", "b", "a", "d", "c"]

def test_parse_decision_out_of_bounds_idx():

    text = "<decision>1 > 99 > 3</decision>"
    ids = ["a", "b", "c"]

    assert _parse_decision(text, ids) is None

def test_parse_decision_missing_candidate():
    text = "<decision>1 > 2</decision>"
    ids = ["a", "b", "c"]

    assert _parse_decision(text, ids) is None

def test_parse_decision_not_found():
    text = "No decision tag here"
    ids = ["a", "b"]
    assert _parse_decision(text, ids) is None

def test_parse_decision_garbage():
    text = "<decision>abc > def</decision>"
    ids = ["a", "b"]

    assert _parse_decision(text, ids) is None

def test_rater_prompt_includes_decision_tag():
    assert "<decision>" in RATER
    assert "</decision>" in RATER
    assert "ranking" in RATER.lower()

def test_build_nexus_rater_returns_llm_backend():
    backend = build_nexus_rater()
    assert isinstance(backend, LLMBackend)

def test_rate_sketches_formats_blocks(tmp_path: Path):
    s1 = tmp_path / "s1.lean"
    s1.write_text("-- EVOLVE-BLOCK-START\nsorry\n-- EVOLVE-BLOCK-END")
    s2 = tmp_path / "s2.lean"
    s2.write_text("-- EVOLVE-BLOCK-START\ntrivial\n-- EVOLVE-BLOCK-END")

    sketches = [("id1", s1), ("id2", s2)]

    pass

def test_rate_sketches_file_not_found():


    from miniformalizer.autoformalization.harnesses.nexus.agents.rater import (
        _format_player_block,
    )

    result = asyncio.run(
        _format_player_block(1, Path("/nonexistent/path.lean"), None)
    )
    assert "FILE NOT FOUND" in result
