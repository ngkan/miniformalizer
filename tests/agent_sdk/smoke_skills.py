from __future__ import annotations

import asyncio
import json
import os
import tempfile
import textwrap
from pathlib import Path

from miniformalizer.agent_sdk.skills import (
    Skill,
    SkillToolset,
    load_skill_from_dir,
    load_skills_from_dir,
)
from miniformalizer.agent_sdk.agent import Agent
from miniformalizer.agent_sdk.events import Final, ToolCall, ToolResult, UsageChunk
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse

def _write_skill(root: Path, name: str, description: str, body: str = "",
                 **extra_frontmatter: str) -> tuple[Path, Path]:

    root.mkdir(parents=True, exist_ok=True)
    extra = "\n".join(f"{k}: {v}" for k, v in extra_frontmatter.items())
    content = f"""\
---
name: {name}
description: {description}
{extra}---
{body}
"""
    md = root / "SKILL.md"
    md.write_text(content)
    return root, md

def _write_ref(skill_root: Path, rel_path: str, content: str) -> Path:
    p = skill_root / rel_path
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content)
    return p

def _write_script(skill_root: Path, name: str, content: str) -> Path:
    p = skill_root / "scripts" / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content)
    return p

def test_load_skill_minimal() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "greet-skill"
        _write_skill(root, "greet-skill", "Says hello.", "Hello world!")
        sk = load_skill_from_dir(root)

    assert sk.name == "greet-skill"
    assert sk.description == "Says hello."
    assert sk.instructions == "Hello world!"
    assert sk.license is None
    assert sk.compatibility is None
    assert sk.metadata == {}
    assert sk._root == root.resolve()

def test_load_skill_with_optional_fields() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "my-skill"
        _write_skill(
            root, "my-skill", "Does stuff.",
            "# Instructions",
            license="MIT",
            compatibility="requires git",
        )
        sk = load_skill_from_dir(root)

    assert sk.license == "MIT"
    assert sk.compatibility == "requires git"

def test_load_skill_with_metadata() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "meta-skill"
        md = root / "SKILL.md"
        root.mkdir(parents=True)
        md.write_text("""\
---
name: meta-skill
description: Has extra metadata.
metadata:
  author: test-org
  version: "2.0"
  tags: lean-math
---
Body here.
""")
        sk = load_skill_from_dir(root)

    assert sk.metadata == {"author": "test-org", "version": "2.0", "tags": "lean-math"}

def test_load_skill_missing_skmd() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "no-md"
        root.mkdir()
        try:
            load_skill_from_dir(root)
            assert False, "Should have raised"
        except FileNotFoundError:
            pass

def test_load_skill_missing_name() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "no-name"
        root.mkdir()
        (root / "SKILL.md").write_text("---\ndescription: Hi\n---\nbody\n")
        try:
            load_skill_from_dir(root)
            assert False
        except ValueError as exc:
            assert "missing required 'name'" in str(exc)

def test_load_skill_missing_description() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "no-desc"
        root.mkdir()
        (root / "SKILL.md").write_text("---\nname: no-desc\n---\nbody\n")
        try:
            load_skill_from_dir(root)
            assert False
        except ValueError as exc:
            assert "missing required 'description'" in str(exc)

def test_load_skill_with_references_and_subdirs() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "ref-skill"
        _write_skill(root, "ref-skill", "Has references.")
        _write_ref(root, "references/api.md", "# API Ref")
        _write_ref(root, "references/nested/forms.md", "# Forms")
        _write_ref(root, "references/nested/deep/guide.md", "# Deep Guide")

        sk = load_skill_from_dir(root)
        resources = sk.list_resources()

        assert "references/api.md" in resources
        assert "references/nested/forms.md" in resources
        assert "references/nested/deep/guide.md" in resources

def test_load_skill_with_scripts() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "script-skill"
        _write_skill(root, "script-skill", "Has scripts.")
        _write_script(root, "run.py", "print('ok')")

        sk = load_skill_from_dir(root)

        assert sk.list_scripts() == ["run.py"]
        assert sk.read_resource("scripts/run.py") == "print('ok')"

def test_load_skills_from_dir_multiple() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        _write_skill(base / "skill-a", "skill-a", "First skill.")
        _write_skill(base / "skill-b", "skill-b", "Second skill.")

        (base / "not-a-skill").mkdir()

        skills = load_skills_from_dir(base)

    names = {s.name for s in skills}
    assert names == {"skill-a", "skill-b"}

def test_load_skills_from_dir_invalid_skipped() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        _write_skill(base / "good", "good", "Valid.")
        (base / "bad").mkdir()
        (base / "bad" / "SKILL.md").write_text("---\nname: bad\n---\n")

        skills = load_skills_from_dir(base)

    names = {s.name for s in skills}
    assert names == {"good"}

def test_load_skills_from_dir_nonexistent() -> None:
    skills = load_skills_from_dir(Path("/nonexistent/skills/dir"))
    assert skills == []

def test_read_resource() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "r-skill"
        _write_skill(root, "r-skill", "Test read.")
        _write_ref(root, "references/doc.md", "doc content")

        sk = load_skill_from_dir(root)
        assert sk.read_resource("references/doc.md") == "doc content"

def test_read_resource_missing() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "r-skill"
        _write_skill(root, "r-skill", "Test read.")

        sk = load_skill_from_dir(root)
        try:
            sk.read_resource("references/nope.md")
            assert False
        except ValueError as exc:
            assert "not found" in str(exc)

def test_path_traversal_blocked() -> None:
    with tempfile.TemporaryDirectory() as td:
        root = Path(td) / "safe-skill"
        _write_skill(root, "safe-skill", "Test safety.")

        sk = load_skill_from_dir(root)
        try:
            sk.read_resource("../../etc/passwd")
            assert False
        except ValueError as exc:
            assert "escapes" in str(exc) or "not found" in str(exc)

def test_toolset_list_skills() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        _write_skill(base / "s1", "s1", "Skill one.")
        _write_skill(base / "s2", "s2", "Skill two.")

        skills = load_skills_from_dir(base)
        ts = SkillToolset(skills=skills)
        tools = asyncio.run(ts.list_tools())

    tool_names = {t.name for t in tools}
    assert tool_names == {"list_skills", "use_skill", "list_skill_resources",
                          "read_skill_resource", "run_skill_script"}

async def _get_tool(ts: SkillToolset, name: str):
    tools = await ts.list_tools()
    for t in tools:
        if t.name == name:
            return t
    raise KeyError(f"Tool {name!r} not found")

async def _test_use_skill() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        root = base / "helper"
        _write_skill(root, "helper", "A helper.", "# Step 1\nDo the thing.\n# Step 2\nDone.")
        _write_ref(root, "references/api.md", "# API")

        skills = load_skills_from_dir(base)
        ts = SkillToolset(skills=skills)
        tool = await _get_tool(ts, "use_skill")

        result = await tool.run({"skill_name": "helper"})
        assert "Step 1" in result
        assert "Step 2" in result
        assert "Resources" in result

    result = await tool.run({"skill_name": "nope"})
    assert "not found" in result.lower() or "available" in result.lower()

def test_use_skill() -> None:
    asyncio.run(_test_use_skill())

async def _test_list_skill_resources() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        root = base / "rskill"
        _write_skill(root, "rskill", "Has resources.")
        _write_ref(root, "references/ref.md", "ref")
        _write_ref(root, "references/sub/data.md", "nested")
        _write_script(root, "tool.py", "print('hi')")

        skills = load_skills_from_dir(base)
        ts = SkillToolset(skills=skills)
        tool = await _get_tool(ts, "list_skill_resources")

        result = await tool.run({"skill_name": "rskill"})
        assert "references/ref.md" in result
        assert "references/sub/data.md" in result
        assert "scripts/tool.py" in result

def test_list_skill_resources() -> None:
    asyncio.run(_test_list_skill_resources())

async def _test_read_skill_resource() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        root = base / "docskill"
        _write_skill(root, "docskill", "Has docs.")
        _write_ref(root, "references/guide.md", "# Guide\n\nContent here.")

        skills = load_skills_from_dir(base)
        ts = SkillToolset(skills=skills)
        tool = await _get_tool(ts, "read_skill_resource")

        result = await tool.run({"skill_name": "docskill", "resource_path": "references/guide.md"})
        assert "Guide" in result
        assert "Content" in result

def test_read_skill_resource() -> None:
    asyncio.run(_test_read_skill_resource())

async def _test_run_skill_script() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        root = base / "execskill"
        _write_skill(root, "execskill", "Has scripts.")
        _write_script(root, "hello.py", "print('hello from script')")

        skills = load_skills_from_dir(base)
        ts = SkillToolset(skills=skills, script_timeout=10.0)
        tool = await _get_tool(ts, "run_skill_script")

        result = await tool.run({"skill_name": "execskill", "script_path": "scripts/hello.py"})
        assert "hello from script" in result

        result2 = await tool.run({"skill_name": "execskill", "script_path": "hello.py"})
        assert "hello from script" in result2

def test_run_skill_script() -> None:
    asyncio.run(_test_run_skill_script())

async def _test_run_skill_script_with_args() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        root = base / "argskill"
        _write_skill(root, "argskill", "Script with args.")
        _write_script(root, "echo.py",
                      "import sys; print(' '.join(sys.argv[1:]))")

        skills = load_skills_from_dir(base)
        ts = SkillToolset(skills=skills)
        tool = await _get_tool(ts, "run_skill_script")

        result = await tool.run({"skill_name": "argskill", "script_path": "echo.py", "arguments": "one two three"})
        assert "one two three" in result

def test_run_skill_script_args() -> None:
    asyncio.run(_test_run_skill_script_with_args())

async def _test_run_script_timeout() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        root = base / "slowskill"
        _write_skill(root, "slowskill", "Slow script.")
        _write_script(root, "slow.py", "import time; time.sleep(10)")

        skills = load_skills_from_dir(base)
        ts = SkillToolset(skills=skills, script_timeout=0.5)
        tool = await _get_tool(ts, "run_skill_script")

        result = await tool.run({"skill_name": "slowskill", "script_path": "slow.py"})
        assert "timed out" in result.lower()

def test_run_script_timeout() -> None:
    asyncio.run(_test_run_script_timeout())

def test_additional_tools_included() -> None:
    def my_extra_fn(x: int) -> str:

        return f"got {x}"

    ts = SkillToolset(skills=[], additional_tools=[my_extra_fn])
    tools = asyncio.run(ts.list_tools())
    names = {t.name for t in tools}
    assert "my_extra_fn" in names
    assert "list_skills" in names

class _SkillDiscoveryLLM(LLMBackend):

    def __init__(self) -> None:
        self.calls = 0

    async def complete(
        self, messages: list[dict], tools: list[dict] | None = None, **kwargs
    ) -> LLMResponse:
        self.calls += 1

        if self.calls == 1:

            return LLMResponse(
                message={
                    "role": "assistant",
                    "content": None,
                    "tool_calls": [{
                        "id": "call_1",
                        "type": "function",
                        "function": {"name": "list_skills", "arguments": "{}"},
                    }],
                },
                usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
            )
        elif self.calls == 2:

            return LLMResponse(
                message={
                    "role": "assistant",
                    "content": None,
                    "tool_calls": [{
                        "id": "call_2",
                        "type": "function",
                        "function": {
                            "name": "use_skill",
                            "arguments": json.dumps({"skill_name": "helper"}),
                        },
                    }],
                },
                usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
            )
        else:

            return LLMResponse(
                message={
                    "role": "assistant",
                    "content": "I loaded the skill and followed its instructions.",
                },
                usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
            )

async def _run_agent_with_skills() -> None:
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "skills"
        base.mkdir()
        _write_skill(
            base / "helper", "helper",
            "Helps with tasks.",
            "Step 1: greet. Step 2: answer."
        )
        skills = load_skills_from_dir(base)
        ts = SkillToolset(skills=skills)

        agent = Agent(
            name="tester",
            instruction="You have skills available. Use them.",
            llm=_SkillDiscoveryLLM(),
            tools=[ts],
            max_iterations=5,
        )

        events = [e async for e in agent.run("Do something")]
        finals = [e for e in events if isinstance(e, Final)]
        assert len(finals) == 1
        assert finals[0].text is not None
        assert "instructions" in finals[0].text.lower() or "loaded" in finals[0].text.lower()

def test_agent_integration() -> None:
    asyncio.run(_run_agent_with_skills())

def test_aclose_noop() -> None:
    ts = SkillToolset()
    asyncio.run(ts.aclose())

if __name__ == "__main__":
    test_load_skill_minimal()
    test_load_skill_with_optional_fields()
    test_load_skill_with_metadata()
    test_load_skill_missing_skmd()
    test_load_skill_missing_name()
    test_load_skill_missing_description()
    test_load_skill_with_references_and_subdirs()
    test_load_skill_with_scripts()
    test_load_skills_from_dir_multiple()
    test_load_skills_from_dir_invalid_skipped()
    test_load_skills_from_dir_nonexistent()
    test_read_resource()
    test_read_resource_missing()
    test_path_traversal_blocked()
    test_toolset_list_skills()
    test_use_skill()
    test_list_skill_resources()
    test_read_skill_resource()
    test_run_skill_script()
    test_run_skill_script_args()
    test_run_script_timeout()
    test_additional_tools_included()
    test_agent_integration()
    test_aclose_noop()
    print("all ok")
