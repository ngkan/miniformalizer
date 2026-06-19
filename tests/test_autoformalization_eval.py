from __future__ import annotations

import tempfile
from pathlib import Path

import pytest

from miniformalizer.autoformalization.eval import (
    compute_arr,
    compute_from_metrics_log,
    compute_pb,
    compute_psr,
    compute_scc,
    verifier_equivalent_cost,
)

def test_scc_normal():
    assert compute_scc(10, 8) == 0.8

def test_scc_perfect():
    assert compute_scc(5, 5) == 1.0

def test_scc_zero():
    assert compute_scc(5, 0) == 0.0

def test_scc_zero_items():
    assert compute_scc(0, 0) == 0.0

def test_arr_normal():
    assert compute_arr([0, 1, 2, 3]) == 1.5

def test_arr_empty():
    assert compute_arr([]) == 0.0

def test_arr_single():
    assert compute_arr([5]) == 5.0

def test_psr_normal():
    assert compute_psr(10, 7) == 0.7

def test_psr_perfect():
    assert compute_psr(3, 3) == 1.0

def test_psr_zero():
    assert compute_psr(3, 0) == 0.0

def test_psr_zero_items():
    assert compute_psr(0, 0) == 0.0

def test_pb_true():
    assert compute_pb(5, 5) is True

def test_pb_false():
    assert compute_pb(5, 3) is False

def test_pb_zero():
    assert compute_pb(0, 0) is True

def test_vec_basic():
    cost = verifier_equivalent_cost(100, 10, alpha=0.10)
    assert cost == 101.0

def test_vec_no_oracle():
    assert verifier_equivalent_cost(50, 0) == 50.0

def test_vec_custom_alpha():
    cost = verifier_equivalent_cost(10, 20, alpha=0.5)
    assert cost == 20.0

def test_parse_empty_file_raises():
    with pytest.raises(FileNotFoundError):
        compute_from_metrics_log("/nonexistent/metrics.jsonl")

def test_parse_metrics_with_stage1():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "metrics.jsonl"
        lines = [
            '{"ts":"t1","run_id":"r1","event":"run_start","data":{"pipeline":"m2f"}}',
            '{"ts":"t2","run_id":"r1","event":"dataset_loaded","data":{"count":5}}',
            '{"ts":"t3","run_id":"r1","event":"stage1_done","data":{"items_processed":5,"items_compiled":4,"verifier_calls":12,"oracle_calls":6}}',
            '{"ts":"t4","run_id":"r1","event":"run_end","data":{"items_compiled":4}}',
        ]
        p.write_text("\n".join(lines) + "\n")

        result = compute_from_metrics_log(p)
        assert result["run_id"] == "r1"
        assert result["pipeline"] == "m2f"
        assert result["items_processed"] == 5
        assert result["items_compiled"] == 4
        assert result["total_verifier_calls"] == 12
        assert result["total_oracle_calls"] == 6
        assert result["scc"] == 0.8
        assert result["pb"] is False

def test_parse_metrics_with_both_stages():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "metrics.jsonl"
        lines = [
            '{"ts":"t1","run_id":"r1","event":"run_start","data":{}}',
            '{"ts":"t2","run_id":"r1","event":"stage1_done","data":{"items_processed":5,"items_compiled":4,"verifier_calls":10,"oracle_calls":5}}',
            '{"ts":"t3","run_id":"r1","event":"stage2_done","data":{"items_processed":5,"items_repaired":3,"verifier_calls":20,"oracle_calls":10}}',
            '{"ts":"t4","run_id":"r1","event":"run_end","data":{}}',
        ]
        p.write_text("\n".join(lines) + "\n")

        result = compute_from_metrics_log(p)
        assert result["items_compiled"] == 4
        assert result["items_repaired"] == 3
        assert result["total_verifier_calls"] == 30
        assert result["total_oracle_calls"] == 15
        assert result["psr"] == 0.6

def test_parse_metrics_skips_bad_lines():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "metrics.jsonl"
        p.write_text(
            '{"ts":"t1","run_id":"r1","event":"run_start","data":{}}\n'
            'garbage line\n'
            '\n'
            '{"ts":"t3","run_id":"r1","event":"stage1_done","data":{"items_processed":3,"items_compiled":3,"verifier_calls":5,"oracle_calls":2}}\n'
            '{"ts":"t4","run_id":"r1","event":"run_end","data":{}}\n'
        )
        result = compute_from_metrics_log(p)
        assert result["items_processed"] == 3
        assert result["items_compiled"] == 3

def test_parse_metrics_run_end_overrides():

    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "metrics.jsonl"
        lines = [
            '{"ts":"t1","run_id":"r1","event":"run_start","data":{}}',
            '{"ts":"t2","run_id":"r1","event":"stage1_done","data":{"items_processed":5,"items_compiled":4,"verifier_calls":10,"oracle_calls":5}}',
            '{"ts":"t3","run_id":"r1","event":"run_end","data":{"total_verifier_calls":11,"total_oracle_calls":6}}',
        ]
        p.write_text("\n".join(lines) + "\n")

        result = compute_from_metrics_log(p)
        assert result["total_verifier_calls"] == 11
        assert result["total_oracle_calls"] == 6
