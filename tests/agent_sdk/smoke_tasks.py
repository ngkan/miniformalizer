from __future__ import annotations

import asyncio

import pytest

from miniformalizer.tasks import TaskPool

def test_rejects_zero_max_concurrent() -> None:
    with pytest.raises(ValueError):
        TaskPool(max_concurrent=0)

async def _ok(value, *, delay: float = 0.0):
    if delay:
        await asyncio.sleep(delay)
    return value

async def _boom(message: str = "boom"):
    raise RuntimeError(message)

async def _run_wait_for_all_captures_exceptions() -> None:
    pool = TaskPool()
    pool.submit(_ok, 1, name="a")
    pool.submit(_boom, name="b")
    pool.submit(_ok, 3, name="c")

    results = dict(await pool.wait_for_all())
    assert results["a"] == 1
    assert results["c"] == 3
    assert isinstance(results["b"], RuntimeError)

    assert len(pool) == 0

def test_wait_for_all_captures_exceptions() -> None:
    asyncio.run(_run_wait_for_all_captures_exceptions())

async def _run_wait_for_all_successful_drops_failures() -> None:
    pool = TaskPool()
    pool.submit(_ok, "x", name="a")
    pool.submit(_boom, name="b")

    results = await pool.wait_for_all_successful()
    assert results == [("a", "x")]

def test_wait_for_all_successful_drops_failures() -> None:
    asyncio.run(_run_wait_for_all_successful_drops_failures())

def test_empty_pool_short_circuits() -> None:
    async def go() -> None:
        pool = TaskPool()
        assert await pool.wait_for_all() == []
        assert await pool.wait_for_all_successful() == []
        assert await pool.wait_for_first_success() is None
        assert await pool.wait_until_first_failure_or_all_success() == []

    asyncio.run(go())

async def _run_first_success_returns_and_cancels_rest() -> None:
    started = {"slow": False}
    cancelled = asyncio.Event()

    async def fast():
        return "winner"

    async def slow():
        started["slow"] = True
        try:
            await asyncio.sleep(10)
        except asyncio.CancelledError:
            cancelled.set()
            raise
        return "too-late"

    pool = TaskPool()
    slow_task = pool.submit(slow, name="slow")
    pool.submit(fast, name="fast")

    result = await pool.wait_for_first_success()
    assert result == "winner"

    await asyncio.sleep(0)
    assert slow_task.cancelled() or cancelled.is_set()
    assert len(pool) == 0

def test_first_success_returns_and_cancels_rest() -> None:
    asyncio.run(_run_first_success_returns_and_cancels_rest())

async def _run_first_success_none_when_all_falsy() -> None:
    pool = TaskPool()
    pool.submit(_ok, "", name="a")
    pool.submit(_ok, 0, name="b")
    pool.submit(_ok, None, name="c")
    assert await pool.wait_for_first_success() is None

def test_first_success_none_when_all_falsy() -> None:
    asyncio.run(_run_first_success_none_when_all_falsy())

async def _run_first_success_skips_exceptions_then_finds_truthy() -> None:
    pool = TaskPool()
    pool.submit(_boom, name="err")
    pool.submit(_ok, "good", delay=0.01, name="good")

    assert await pool.wait_for_first_success() == "good"

def test_first_success_skips_exceptions_then_finds_truthy() -> None:
    asyncio.run(_run_first_success_skips_exceptions_then_finds_truthy())

async def _run_all_success_returns_every_result() -> None:
    pool = TaskPool()
    pool.submit(_ok, 1, name="a")
    pool.submit(_ok, 2, name="b")
    results = dict(await pool.wait_until_first_failure_or_all_success())
    assert results == {"a": 1, "b": 2}

def test_all_success_returns_every_result() -> None:
    asyncio.run(_run_all_success_returns_every_result())

async def _run_stops_on_first_falsy() -> None:
    pool = TaskPool()
    pool.submit(_ok, 0, name="falsy")
    pool.submit(_ok, "later", delay=0.05, name="later")
    out = await pool.wait_until_first_failure_or_all_success()
    assert out == [("falsy", 0)]

def test_stops_on_first_falsy() -> None:
    asyncio.run(_run_stops_on_first_falsy())

async def _run_stops_on_first_exception() -> None:
    pool = TaskPool()
    pool.submit(_boom, "kaboom", name="err")
    pool.submit(_ok, "later", delay=0.05, name="later")
    out = await pool.wait_until_first_failure_or_all_success()
    assert len(out) == 1
    name, result = out[0]
    assert name == "err"
    assert isinstance(result, RuntimeError)

def test_stops_on_first_exception() -> None:
    asyncio.run(_run_stops_on_first_exception())

async def _run_max_concurrent_bounds_inflight() -> None:
    inflight = 0
    peak = 0
    lock = asyncio.Lock()

    async def job():
        nonlocal inflight, peak
        async with lock:
            inflight += 1
            peak = max(peak, inflight)
        await asyncio.sleep(0.02)
        async with lock:
            inflight -= 1
        return True

    pool = TaskPool(max_concurrent=2)
    for i in range(6):
        pool.submit(job, name=f"j{i}")
    results = await pool.wait_for_all()

    assert len(results) == 6
    assert all(r is True for _, r in results)
    assert peak <= 2, f"peak in-flight {peak} exceeded max_concurrent=2"

def test_max_concurrent_bounds_inflight() -> None:
    asyncio.run(_run_max_concurrent_bounds_inflight())

async def _run_cancel_all_clears_tasks() -> None:
    pool = TaskPool()
    t = pool.submit(_ok, "x", delay=10, name="slow")
    assert len(pool) == 1
    pool.cancel_all()
    assert len(pool) == 0
    await asyncio.sleep(0)
    assert t.cancelled()

def test_cancel_all_clears_tasks() -> None:
    asyncio.run(_run_cancel_all_clears_tasks())

if __name__ == "__main__":
    test_rejects_zero_max_concurrent()
    test_wait_for_all_captures_exceptions()
    test_wait_for_all_successful_drops_failures()
    test_empty_pool_short_circuits()
    test_first_success_returns_and_cancels_rest()
    test_first_success_none_when_all_falsy()
    test_first_success_skips_exceptions_then_finds_truthy()
    test_all_success_returns_every_result()
    test_stops_on_first_falsy()
    test_stops_on_first_exception()
    test_max_concurrent_bounds_inflight()
    test_cancel_all_clears_tasks()
    print("ok")
