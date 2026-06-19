from __future__ import annotations

import asyncio
from contextlib import asynccontextmanager
from pathlib import Path

from miniformalizer.agent_sdk.session import Session, ToolContext
from miniformalizer.tools.bundles import local_lean_toolkit
from miniformalizer.tools.lean_pantograph import make_pantograph_semantic_tools

class _Goal:
    def __str__(self) -> str:
        return "n : Nat\n\u22a2 n = n"

class _Target:
    goal_state = _Goal()

class _FakeServer:
    def __init__(self) -> None:
        self.checked: list[tuple[str, bool]] = []

    async def expr_type_async(self, expr: str) -> str:
        return f"type of {expr}"

    async def env_inspect_async(
        self,
        name: str,
        print_value: bool = False,
        print_dependency: bool = False,
    ) -> dict:
        return {
            "type": f"type of {name}",
            "source": "Fake.lean",
            "print_value": print_value,
            "print_dependency": print_dependency,
        }

    async def check_compile_async(self, code: str, read_header: bool = False):
        self.checked.append((code, read_header))
        return []

    async def load_sorry_async(self, body: str):
        assert "import " not in body
        return [_Target()]

class _FakePool:
    def __init__(self) -> None:
        self.server = _FakeServer()
        self.leases = 0

    @asynccontextmanager
    async def lease(self):
        self.leases += 1
        yield self.server

def _tools(tmp_path: Path, pool: _FakePool):
    target = tmp_path / "Main.lean"
    target.write_text("import Init\n\ntheorem t : True := by\n  sorry\n")
    tools = make_pantograph_semantic_tools(
        project_dir=tmp_path,
        target_file=target,
        pantograph_pool=pool,
    )
    return {tool.__name__: tool for tool in tools}, target

def test_lean_type_of_uses_target_environment(tmp_path: Path):
    pool = _FakePool()
    tools, _ = _tools(tmp_path, pool)

    out = asyncio.run(tools["lean_type_of"]("Nat.add_comm"))

    assert "Nat.add_comm" in out
    assert "type of Nat.add_comm" in out
    assert pool.leases == 1

def test_lean_decl_info_keeps_values_off_by_default(tmp_path: Path):
    pool = _FakePool()
    tools, _ = _tools(tmp_path, pool)

    out = asyncio.run(tools["lean_decl_info"]("Nat.add_comm"))

    assert "Nat.add_comm" in out
    assert "type of Nat.add_comm" in out
    assert "Fake.lean" in out
    assert '"print_value": false' in out
    assert '"print_dependency": false' in out

def test_lean_check_snippet_rejects_import_lines(tmp_path: Path):
    pool = _FakePool()
    tools, _ = _tools(tmp_path, pool)

    out = asyncio.run(tools["lean_check_snippet"]("import Mathlib\n#check Nat"))

    assert out.startswith("Rejected:")
    assert "do not include imports" in out
    assert pool.leases == 0

def test_lean_check_snippet_checks_body_only_code(tmp_path: Path):
    pool = _FakePool()
    tools, _ = _tools(tmp_path, pool)

    out = asyncio.run(tools["lean_check_snippet"]("example : True := by trivial"))

    assert out.startswith("LEAN SNIPPET OK")

    (checked_code, read_header), = pool.server.checked
    assert read_header is False
    assert "import" not in checked_code
    assert checked_code.endswith("example : True := by trivial")
    assert "set_option autoImplicit false" in checked_code

def test_lean_sorry_goals_strips_import_header(tmp_path: Path):
    pool = _FakePool()
    tools, target = _tools(tmp_path, pool)

    out = asyncio.run(tools["lean_sorry_goals"](str(target)))

    assert "1 sorry goal(s)" in out
    assert "goal 1:" in out
    assert "\u22a2 n = n" in out

def test_tools_can_read_project_and_target_from_tool_context(tmp_path: Path):
    pool = _FakePool()
    target = tmp_path / "Main.lean"
    target.write_text("import Init\n\n#check Nat\n")
    tools = {
        tool.__name__: tool
        for tool in make_pantograph_semantic_tools(pantograph_pool=pool)
    }
    ctx = ToolContext(
        Session(state={"project_dir": str(tmp_path), "target_file": "Main.lean"})
    )

    out = asyncio.run(tools["lean_type_of"]("Nat", tool_context=ctx))

    assert "type of Nat" in out
    assert pool.leases == 1

def test_local_lean_toolkit_includes_pantograph_semantic_tools(tmp_path: Path):
    pool = _FakePool()
    target = tmp_path / "Main.lean"
    target.write_text("import Init\n")

    names = {
        getattr(tool, "__name__", "")
        for tool in local_lean_toolkit(
            project_dir=tmp_path,
            target_file=target,
            pantograph_pool=pool,
        )
    }

    assert {
        "lean_type_of",
        "lean_decl_info",
        "lean_check_snippet",
        "lean_sorry_goals",
    } <= names
