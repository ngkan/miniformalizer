from __future__ import annotations

import json
import tempfile
from pathlib import Path

from miniformalizer.autoformalization.harnesses.m2f.logging import (
    CheckpointManager,
    HistoryWriter,
    MetricsWriter,
    ModelCallLogger,
    new_run_id,
)

def test_new_run_id_unique():
    ids = {new_run_id() for _ in range(100)}
    assert len(ids) == 100

def test_new_run_id_length():
    assert len(new_run_id()) == 12

def test_metrics_writer_appends_jsonl():
    with tempfile.TemporaryDirectory() as tmp:
        mp = Path(tmp) / "metrics.jsonl"
        mw = MetricsWriter(mp, "run-1")
        mw.run_start(pipeline="m2f")
        mw.item_start(0, "Lemma 1.1")
        mw.item_end(0, "Lemma 1.1", "compiled")
        mw.run_end(totals={"items": 1})

        lines = mp.read_text().strip().splitlines()
        assert len(lines) == 4
        events = [json.loads(line)["event"] for line in lines]
        assert events == ["run_start", "item_start", "item_end", "run_end"]

def test_metrics_writer_counts():
    with tempfile.TemporaryDirectory() as tmp:
        mp = Path(tmp) / "metrics.jsonl"
        mw = MetricsWriter(mp, "run-1")
        assert mw.total_verifier_calls() == 0
        assert mw.total_oracle_calls() == 0

        mw.lean_check("ok", file_path="f.lean")
        mw.lean_check("fail", file_path="f.lean")
        mw.oracle_call(agent="prover")
        mw.oracle_call()
        mw.oracle_call(agent="fixer")

        assert mw.total_verifier_calls() == 2
        assert mw.total_oracle_calls() == 3

def test_metrics_writer_log_generic():
    with tempfile.TemporaryDirectory() as tmp:
        mp = Path(tmp) / "metrics.jsonl"
        mw = MetricsWriter(mp, "run-1")
        mw.log("custom_event", {"key": "val"})
        obj = json.loads(mp.read_text().strip())
        assert obj["event"] == "custom_event"
        assert obj["data"]["key"] == "val"

def test_history_writer_appends_jsonl():
    with tempfile.TemporaryDirectory() as tmp:
        hp = Path(tmp) / "history.jsonl"
        hw = HistoryWriter(hp, "run-1")
        hw.append(
            pipeline="proof", lean_file="f.lean", task_id="0",
            kind="plan", payload={"round": 1}, summary="plan summary",
        )
        hw.append(
            pipeline="proof", lean_file="f.lean", task_id="0",
            kind="write", payload={"round": 2},
        )
        hw.append(
            pipeline="proof", lean_file="f.lean", task_id="1",
            kind="plan", payload={"round": 1},
        )

        lines = hp.read_text().strip().splitlines()
        assert len(lines) == 3

def test_history_writer_recent_for_target():
    with tempfile.TemporaryDirectory() as tmp:
        hp = Path(tmp) / "history.jsonl"
        hw = HistoryWriter(hp, "run-1")
        for i in range(10):
            hw.append(
                pipeline="proof", lean_file="f.lean", task_id=str(i % 3),
                kind="write", payload={"round": i},
            )

        recents = hw.recent_for_target("1", window=3)
        assert len(recents) == 3
        for r in recents:
            assert r["task_id"] == "1"

        rounds = [r["payload"]["round"] for r in recents]
        assert rounds == sorted(rounds)

def test_history_writer_recent_for_target_empty():
    with tempfile.TemporaryDirectory() as tmp:
        hp = Path(tmp) / "history.jsonl"
        hw = HistoryWriter(hp, "run-1")
        assert hw.recent_for_target("nonexistent") == []

    hw2 = HistoryWriter(Path(tmp) / "nonexistent.jsonl", "run-2")
    assert hw2.recent_for_target("x") == []

def test_checkpoint_read_default_zero():
    with tempfile.TemporaryDirectory() as tmp:
        cp = Path(tmp) / "ckpt.json"
        cm = CheckpointManager(cp)
        assert cm.read() == 0

def test_checkpoint_write_and_read():
    with tempfile.TemporaryDirectory() as tmp:
        cp = Path(tmp) / "ckpt.json"
        cm = CheckpointManager(cp)
        cm.write(7)
        assert cm.read() == 7
        cm.write(42)
        assert cm.read() == 42

def test_checkpoint_creates_parent_dir():
    with tempfile.TemporaryDirectory() as tmp:
        cp = Path(tmp) / "sub" / "ckpt.json"
        cm = CheckpointManager(cp)
        cm.write(3)
        assert cp.exists()
        assert cm.read() == 3

def test_model_call_logger_creates_files():
    with tempfile.TemporaryDirectory() as tmp:
        mcl = ModelCallLogger(Path(tmp) / "calls")
        d = mcl.log_call(
            "Prover", "the prompt", stdout="output text",
            stderr="error text", tokens=100,
        )
        assert d.exists()
        assert (d / "prompt.txt").read_text() == "the prompt"
        assert (d / "stdout.txt").read_text() == "output text"
        assert (d / "stderr.txt").read_text() == "error text"
        meta = json.loads((d / "meta.json").read_text())
        assert meta["agent"] == "Prover"
        assert meta["tokens"] == 100

def test_model_call_logger_minimal():
    with tempfile.TemporaryDirectory() as tmp:
        mcl = ModelCallLogger(Path(tmp) / "calls")
        d = mcl.log_call("Agent", "prompt")
        assert d.exists()
        assert (d / "prompt.txt").exists()
        assert not (d / "stdout.txt").exists()
        assert not (d / "stderr.txt").exists()

def test_parse_token_footer():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "stdout.txt"
        p.write_text("some output\n── tokens: 42\n")
        assert ModelCallLogger.parse_token_footer(p) == 42

def test_parse_token_footer_not_found():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "stdout.txt"
        p.write_text("no token footer here\n")
        assert ModelCallLogger.parse_token_footer(p) is None

def test_parse_token_footer_missing_file():
    assert ModelCallLogger.parse_token_footer("/nonexistent/path") is None
