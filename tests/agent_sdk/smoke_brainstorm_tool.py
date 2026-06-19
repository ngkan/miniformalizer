from __future__ import annotations

import asyncio

import pytest

from miniformalizer.autoformalization.harnesses.assemble.agents import brainstorm_tool as bt
from miniformalizer.agent_sdk.events import Final
from miniformalizer.agent_sdk.session import Session, ToolContext

class _StubAgent:
    def __init__(self, name: str, output: str | Exception) -> None:
        self.name = name
        self._output = output

    async def run(self, prompt: str, *, session: Session | None = None):

        if isinstance(self._output, Exception):
            raise self._output
        yield Final(author=self.name, text=f"{self._output} (prompt={prompt[:20]})")

class _EchoRater:
    name = "SkeletonRater"

    def __init__(self) -> None:
        self.last_prompt: str | None = None

    async def run(self, prompt: str, *, session: Session | None = None):
        self.last_prompt = prompt
        yield Final(author=self.name, text=f"CHOICE: LaTeX-Translate\nRATIONALE: stub\nPLAN: stub\nLEAVES: none\n\n--- prompt seen ---\n{prompt}")

def _patched_tool(monkeypatch, brainstormers: list, rater) -> callable:

    def fake_build_brainstormer(name, instruction, model, *, project_path, shared_toolsets):
        for stub in brainstormers:
            if stub.name == name:
                return stub
        raise AssertionError(f"unexpected brainstormer name: {name}")

    monkeypatch.setattr(bt, "build_brainstormer", fake_build_brainstormer)
    monkeypatch.setattr(bt, "build_rater", lambda model, **kwargs: rater)

    return bt.make_brainstorm_tool(
        model="stub",
        rater_model="stub",
        project_path=None,
        shared_toolsets=[],
    )

def test_pipeline_all_three_run_and_rater_sees_all(monkeypatch) -> None:
    stubs = [
        _StubAgent("BrainstormLatexTranslate", "translate-skel"),
        _StubAgent("BrainstormLatexGuided", "guided-skel"),
        _StubAgent("BrainstormLeanNative", "native-skel"),
    ]
    rater = _EchoRater()
    tool = _patched_tool(monkeypatch, stubs, rater)

    session = Session(trace_id="trace-1")
    ctx = ToolContext(session=session)

    verdict = asyncio.run(tool("toy problem block", tool_context=ctx))

    assert rater.last_prompt is not None
    for label in ("LaTeX-Translate", "LaTeX-Guided", "Lean-Native"):
        assert f"## {label}" in rater.last_prompt, f"rater missing section {label}"
    for body in ("translate-skel", "guided-skel", "native-skel"):
        assert body in rater.last_prompt, f"rater missing body {body}"
    assert "CHOICE:" in verdict

def test_pipeline_survives_one_brainstormer_failure(monkeypatch) -> None:
    stubs = [
        _StubAgent("BrainstormLatexTranslate", "translate-skel"),
        _StubAgent("BrainstormLatexGuided", RuntimeError("boom")),
        _StubAgent("BrainstormLeanNative", "native-skel"),
    ]
    rater = _EchoRater()
    tool = _patched_tool(monkeypatch, stubs, rater)

    session = Session(trace_id="trace-2")
    ctx = ToolContext(session=session)

    verdict = asyncio.run(tool("another problem", tool_context=ctx))

    assert rater.last_prompt is not None
    assert "## LaTeX-Translate" in rater.last_prompt
    assert "## LaTeX-Guided" in rater.last_prompt
    assert "## Lean-Native" in rater.last_prompt
    assert "RuntimeError" in rater.last_prompt
    assert "boom" in rater.last_prompt
    assert "CHOICE:" in verdict

if __name__ == "__main__":
    pytest.main([__file__, "-x", "-v"])
