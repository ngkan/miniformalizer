from __future__ import annotations

import asyncio
from contextlib import asynccontextmanager
from pathlib import Path

from miniformalizer.autoformalization.common.lean_checker import (
    compile_units_ok,
    verify_source_via_pool,
)

def _unit(messages):
    return {"messages": messages}

def test_compile_units_ok_clean():
    assert compile_units_ok([]) == (True, [])
    assert compile_units_ok([_unit([])]) == (True, [])

def test_compile_units_ok_warning_and_info_pass():
    units = [_unit([{"severity": "warning", "data": "uses sorry"},
                    {"severity": "info", "data": "trace"}])]
    assert compile_units_ok(units) == (True, [])

def test_compile_units_ok_error_fails():
    units = [_unit([{"severity": "error", "data": "type mismatch"}])]
    ok, errors = compile_units_ok(units)
    assert ok is False
    assert errors == ["type mismatch"]

def test_compile_units_ok_numeric_lsp_severity():

    units = [_unit([{"severity": 1, "message": "boom"}])]
    assert compile_units_ok(units) == (False, ["boom"])

class _FakeServer:
    def __init__(self, units):
        self._units = units
        self.seen_body = None
        self.seen_read_header = None

    async def check_compile_async(self, body, read_header=True):
        self.seen_body = body
        self.seen_read_header = read_header
        return self._units

class _FakePool:
    def __init__(self, server):
        self._server = server

    @asynccontextmanager
    async def lease(self):
        yield self._server

SOURCE = "import Mathlib\nimport Architect\n\nset_option maxHeartbeats 400000\ntheorem t : True := by trivial\n"

def test_verify_source_via_pool_strips_imports_keeps_options():
    server = _FakeServer([_unit([])])
    pool = _FakePool(server)
    result = asyncio.run(verify_source_via_pool(pool, SOURCE))
    assert result == (True, [])

    assert server.seen_read_header is False

    assert "import Mathlib" not in server.seen_body
    assert "import Architect" not in server.seen_body
    assert "set_option maxHeartbeats 400000" in server.seen_body
    assert "theorem t" in server.seen_body

def test_verify_source_via_pool_reports_errors():
    server = _FakeServer([_unit([{"severity": "error", "data": "bad"}])])
    result = asyncio.run(verify_source_via_pool(_FakePool(server), SOURCE))
    assert result == (False, ["bad"])

def test_verify_source_via_pool_none_server_signals_fallback():
    result = asyncio.run(verify_source_via_pool(_FakePool(None), SOURCE))
    assert result is None

def test_make_pool_verify_falls_back_without_pool(tmp_path, monkeypatch):
    from miniformalizer.autoformalization.harnesses.blueprint_architect import runner

    path = tmp_path / "M.lean"
    path.write_text(SOURCE)
    called = {}

    async def fake_cold(p, *, project_dir=None, timeout=180.0):
        called["cold"] = True
        return runner.VerifyResult(ok=True, diagnostics=[])

    monkeypatch.setattr(runner, "verify_blueprint", fake_cold)
    verify = runner._make_pool_verify(None, project_dir=tmp_path)
    res = asyncio.run(verify(path))
    assert res.ok and called.get("cold")

def test_make_pool_verify_uses_warm_pool(tmp_path):
    from miniformalizer.autoformalization.harnesses.blueprint_architect import runner

    path = tmp_path / "M.lean"
    path.write_text(SOURCE)
    server = _FakeServer([_unit([{"severity": "error", "data": "nope"}])])
    verify = runner._make_pool_verify(_FakePool(server), project_dir=tmp_path)
    res = asyncio.run(verify(path))
    assert res.ok is False
    assert any(d.message == "nope" for d in res.diagnostics)

def test_make_pool_verify_falls_back_on_pool_exception(tmp_path, monkeypatch):
    from miniformalizer.autoformalization.harnesses.blueprint_architect import runner

    path = tmp_path / "M.lean"
    path.write_text(SOURCE)

    class _BoomPool:
        @asynccontextmanager
        async def lease(self):
            raise RuntimeError("server died")
            yield

    cold = {}

    async def fake_cold(p, *, project_dir=None, timeout=180.0):
        cold["hit"] = True
        return runner.VerifyResult(ok=True, diagnostics=[])

    monkeypatch.setattr(runner, "verify_blueprint", fake_cold)
    verify = runner._make_pool_verify(_BoomPool(), project_dir=tmp_path)
    res = asyncio.run(verify(path))
    assert res.ok and cold.get("hit")
