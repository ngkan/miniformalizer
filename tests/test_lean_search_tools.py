from __future__ import annotations

import asyncio
import builtins

from miniformalizer.tools.lean_search_tools import search_lean_explorer

def test_search_lean_explorer_missing_package_degrades_gracefully(monkeypatch) -> None:
    real_import = builtins.__import__

    def fake_import(name, globals=None, locals=None, fromlist=(), level=0):
        if name == "lean_explore.api":
            raise ModuleNotFoundError("No module named 'lean_explore'", name="lean_explore")
        return real_import(name, globals, locals, fromlist, level)

    monkeypatch.setattr(builtins, "__import__", fake_import)

    out = asyncio.run(search_lean_explorer("Nat addition"))

    assert "LeanExplore unavailable" in out
    assert "lean_leansearch" in out
