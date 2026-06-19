from __future__ import annotations

import json
import multiprocessing as mp
import socket
import sys
import time
import asyncio
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from evaluation.runner import _invoke_method, _start_lock_heartbeat
from evaluation.tracker import Tracker
from evaluation.types import Instance
from evaluation.types import RawResult

def _claim_one_cell(root: str, ready: mp.Barrier, out: mp.Queue) -> None:
    tracker = Tracker(Path(root), "shared")
    ready.wait(timeout=5)
    claimed = tracker.claim("task", "method", "inst")
    if claimed:
        time.sleep(0.2)
        tracker.write_result(
            "task",
            "method",
            "inst",
            RawResult("solved", metrics={"pid": mp.current_process().pid}),
            started_at="start",
            duration_s=0.2,
        )
        tracker.release("task", "method", "inst")
    out.put(claimed)

def _write_same_result(root: str, ready: mp.Barrier, out: mp.Queue) -> None:
    tracker = Tracker(Path(root), "shared")
    ready.wait(timeout=5)
    tracker.write_result(
        "task",
        "method",
        "inst",
        RawResult("solved", metrics={"pid": mp.current_process().pid}),
        started_at="start",
        duration_s=0.01,
    )
    out.put(True)

def _run_processes(target, root: Path, n: int) -> list[bool]:
    ctx = mp.get_context("fork")
    ready = ctx.Barrier(n)
    out = ctx.Queue()
    procs = [ctx.Process(target=target, args=(str(root), ready, out)) for _ in range(n)]
    for proc in procs:
        proc.start()
    results = [out.get(timeout=10) for _ in procs]
    for proc in procs:
        proc.join(timeout=10)
        assert proc.exitcode == 0
    return results

def test_processes_deduplicate_same_cell_with_claim(tmp_path: Path) -> None:
    results = _run_processes(_claim_one_cell, tmp_path, n=6)

    assert results.count(True) == 1
    tracker = Tracker(tmp_path, "shared")
    cell = tracker.load_result("task", "method", "inst")
    assert cell is not None
    assert cell.outcome == "solved"

    history = (tracker.run_dir / "history.jsonl").read_text(encoding="utf-8").splitlines()
    assert len(history) == 1
    assert json.loads(history[0])["instance_id"] == "inst"

def test_atomic_same_path_writes_do_not_corrupt_result_or_history(tmp_path: Path) -> None:
    results = _run_processes(_write_same_result, tmp_path, n=8)

    assert all(results)
    tracker = Tracker(tmp_path, "shared")
    cell = tracker.load_result("task", "method", "inst")
    assert cell is not None
    assert cell.outcome == "solved"
    assert "pid" in cell.metrics

    history = (tracker.run_dir / "history.jsonl").read_text(encoding="utf-8").splitlines()
    assert len(history) == 8
    assert all(json.loads(line)["instance_id"] == "inst" for line in history)

def test_heartbeat_prevents_live_sync_cell_from_being_stolen(tmp_path: Path) -> None:
    tracker = Tracker(tmp_path, "shared", stale_lock_s=0.15)
    assert tracker.claim("task", "method", "inst")

    stop, thread = _start_lock_heartbeat(
        tracker,
        "task",
        "method",
        "inst",
        interval_s=0.03,
    )
    try:
        time.sleep(0.35)
        contender = Tracker(tmp_path, "shared", stale_lock_s=0.15)
        assert not contender.claim("task", "method", "inst")
    finally:
        stop.set()
        thread.join(timeout=2)
        tracker.release("task", "method", "inst")

def test_dead_same_host_pid_lock_is_reclaimed(tmp_path: Path) -> None:
    tracker = Tracker(tmp_path, "shared", stale_lock_s=3600)
    lock = tracker.lock_path("task", "method", "inst")
    lock.parent.mkdir(parents=True, exist_ok=True)
    lock.write_text(
        json.dumps({"pid": 999_999_999, "host": socket.gethostname()}),
        encoding="utf-8",
    )

    assert tracker.claim("task", "method", "inst")
    tracker.release("task", "method", "inst")

def test_sync_method_can_own_inner_asyncio_run(tmp_path: Path) -> None:
    class MethodWithInnerLoop:
        name = "inner-loop"

        def run(self, inst: Instance, workdir: Path) -> RawResult:
            async def _inner() -> RawResult:
                return RawResult("solved", metrics={"id": inst.id})

            return asyncio.run(_inner())

    result = asyncio.run(
        _invoke_method(MethodWithInnerLoop(), Instance("p1"), tmp_path / "work")
    )

    assert result.outcome == "solved"
    assert result.metrics == {"id": "p1"}
