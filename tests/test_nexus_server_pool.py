from __future__ import annotations

import asyncio

import pytest

from miniformalizer.autoformalization.common.lean_checker import server_pool as sp
from miniformalizer.autoformalization.common.lean_checker.server_pool import ServerPool

class _StubServer:
    _counter = 0

    def __init__(self) -> None:
        type(self)._counter += 1
        self.id = type(self)._counter
        self.cleaned = 0

    async def cleanup(self) -> None:
        self.cleaned += 1

@pytest.fixture(autouse=True)
def _patch_create(monkeypatch):
    async def _create(project_dir, src, **kw):
        return _StubServer()

    monkeypatch.setattr(sp, "create_server_for_source", _create)
    _StubServer._counter = 0

def test_acquire_release_reuses_same_object():
    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=2)
        a = await pool.acquire()
        await pool.release(a)
        b = await pool.acquire()
        assert b is a, "released server should be handed back out"
        assert pool.servers_created == 1
        assert pool.reuses == 1
        await pool.close_all()

    asyncio.run(go())

def test_never_exceeds_max_size():
    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=2)
        a = await pool.acquire()
        b = await pool.acquire()
        assert pool.servers_created == 2

        async def _delayed_release():
            await asyncio.sleep(0.01)
            await pool.release(a)

        rel = asyncio.create_task(_delayed_release())
        c = await pool.acquire()
        await rel
        assert c is a, "third acquire should get the released server, not a new one"
        assert pool.servers_created == 2, "must not exceed max_size subprocesses"
        await pool.release(b)
        await pool.release(c)
        await pool.close_all()

    asyncio.run(go())

def test_close_all_cleans_each_server_once():
    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=3)
        servers = [await pool.acquire() for _ in range(3)]
        for s in servers:
            await pool.release(s)
        await pool.close_all()
        assert all(s.cleaned == 1 for s in servers), "each server cleaned exactly once"

    asyncio.run(go())

def test_for_source_extracts_imports():
    src = "import FormalConjectures.Util.ProblemImports\n\ntheorem t : True := by sorry\n"
    pool = ServerPool.for_source("/proj", src, max_size=1)
    assert pool.imports == ["FormalConjectures.Util.ProblemImports"]

def test_release_none_is_noop():
    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=1)
        await pool.release(None)
        s = await pool.acquire()
        assert isinstance(s, _StubServer)
        await pool.close_all()

    asyncio.run(go())

def test_two_concurrent_failures_both_return_none(monkeypatch):

    async def _boom(project_dir, src, **kw):
        await asyncio.sleep(0)
        raise RuntimeError("pantograph down")

    monkeypatch.setattr(sp, "create_server_for_source", _boom)

    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=2)
        r1, r2 = await asyncio.gather(pool.acquire(), pool.acquire())
        assert r1 is None and r2 is None, "both failed creations degrade to None"
        assert pool.servers_created == 0
        await pool.close_all()

    asyncio.run(asyncio.wait_for(go(), timeout=2.0))

def test_create_failure_returns_none_when_no_peers(monkeypatch):
    async def _boom(project_dir, src, **kw):
        raise RuntimeError("pantograph down")

    monkeypatch.setattr(sp, "create_server_for_source", _boom)

    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=2)
        got = await pool.acquire()
        assert got is None, "failed creation with no peers degrades to None"
        assert pool.servers_created == 0, "failed slot must be given back"
        await pool.close_all()

    asyncio.run(go())

def test_lease_yields_then_releases():

    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=2)
        async with pool.lease() as a:
            assert isinstance(a, _StubServer)
            a_id = a.id

        b = await pool.acquire()
        assert b is a, "leased server should be released and reusable"
        assert b.id == a_id
        assert pool.servers_created == 1
        assert pool.reuses == 1
        await pool.release(b)
        await pool.close_all()

    asyncio.run(go())

def test_lease_releases_on_exception():

    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=1)
        with pytest.raises(ValueError, match="boom"):
            async with pool.lease():
                raise ValueError("boom")

        assert pool.servers_created == 1
        b = await pool.acquire()
        assert pool.reuses == 1, "server should have been released despite exception"
        await pool.release(b)
        await pool.close_all()

    asyncio.run(go())

def test_lease_none_passthrough(monkeypatch):

    async def _boom(project_dir, src, **kw):
        raise RuntimeError("pantograph down")

    monkeypatch.setattr(sp, "create_server_for_source", _boom)

    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=1)
        async with pool.lease() as s:
            assert s is None
        assert pool.servers_created == 0
        await pool.close_all()

    asyncio.run(go())

def test_lease_serialization_m_lt_n():

    async def go():
        pool = ServerPool("/proj", ["Init"], max_size=1)
        active = 0
        peak = 0
        go_signal = asyncio.Event()

        async def worker(name: str, i: int):
            nonlocal active, peak

            if i > 0:
                await go_signal.wait()
                go_signal.clear()
            async with pool.lease() as _s:
                active += 1
                peak = max(peak, active)
                active -= 1
            go_signal.set()

        tasks = [
            asyncio.create_task(worker(f"w{i}", i)) for i in range(4)
        ]
        await asyncio.gather(*tasks)
        assert peak == 1, f"peak concurrency {peak}, expected 1 (M=1)"
        assert pool.servers_created == 1
        assert pool.reuses >= 3, f"expected >=3 reuses, got {pool.reuses}"
        await pool.close_all()

    asyncio.run(asyncio.wait_for(go(), timeout=2.0))
