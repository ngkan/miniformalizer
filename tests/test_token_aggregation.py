from __future__ import annotations

import asyncio
import json
import typing as t

from miniformalizer.agent_sdk.agent import (
    Agent,
    LoopAgent,
    ParallelAgent,
    SubagentTool,
)
from miniformalizer.agent_sdk.events import UsageChunk
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse
from miniformalizer.agent_sdk.observers import write_token_report
from miniformalizer.agent_sdk.session import Session

class StubBackend(LLMBackend):


    def __init__(self, model: str = "stub/model-1", *, tool: str | None = None):
        self._model = model
        self._tool = tool

    @property
    def model(self) -> str:
        return self._model

    async def complete(self, messages, tools=None, **kwargs) -> LLMResponse:
        usage = UsageChunk(prompt_tokens=10, completion_tokens=5, reasoning_tokens=2)

        first_turn = not messages or messages[-1].get("role") != "tool"
        if self._tool and first_turn:
            return LLMResponse(
                message={
                    "role": "assistant",
                    "content": "",
                    "tool_calls": [{
                        "id": "call_1",
                        "type": "function",
                        "function": {"name": self._tool, "arguments": '{"prompt": "go"}'},
                    }],
                },
                usage=usage,
            )
        return LLMResponse(message={"role": "assistant", "content": "done"}, usage=usage)

def _agent(name: str = "w", model: str = "stub/model-1", **kw) -> Agent:
    return Agent(name=name, instruction="x", llm=StubBackend(model), tools=[],
                 max_iterations=1, **kw)

def _drain(agent: t.Any) -> None:
    async def go() -> None:
        async for _ in agent.run("prove it", session=Session()):
            pass
    asyncio.run(go())

def test_parallel_agent_aggregates_child_tokens():
    p = ParallelAgent(name="P", agents=[_agent(), _agent()], strategy="wait_for_all")
    _drain(p)
    assert p.total_prompt_tokens == 20
    assert p.total_completion_tokens == 10
    assert p.total_reasoning_tokens == 4
    assert p.total_turns == 2

def test_parallel_agent_aggregates_on_reuse():

    p = ParallelAgent(name="P", agents=[_agent(), _agent()], strategy="wait_for_all")
    _drain(p)
    _drain(p)
    assert p.total_prompt_tokens == 40
    assert p.total_completion_tokens == 20
    assert p.total_turns == 4

def test_parallel_agent_breakdown_splits_by_model():
    p = ParallelAgent(
        name="P",
        agents=[_agent("prover", "goedel-v2"), _agent("reviewer", "opus")],
        strategy="wait_for_all",
    )
    _drain(p)
    assert set(p.tokens_by_role_model) == {("prover", "goedel-v2"), ("reviewer", "opus")}
    assert p.tokens_by_role_model[("prover", "goedel-v2")] == {
        "prompt": 10, "completion": 5, "reasoning": 2, "cached": 0, "turns": 1,
    }

    assert p.total_prompt_tokens == 20

def test_loop_agent_token_aggregation():
    loop = LoopAgent(name="L", worker=_agent(), max_iterations=3)
    _drain(loop)

    assert loop.total_prompt_tokens == 30
    assert loop.total_completion_tokens == 15
    assert loop.total_reasoning_tokens == 6
    assert loop.total_turns == 3
    assert loop.tokens_by_role_model[("w", "stub/model-1")]["turns"] == 3

def _supervisor(child: Agent) -> Agent:
    return Agent(
        name="sup", instruction="x",
        llm=StubBackend("parent-model", tool="delegate"),
        tools=[SubagentTool(child, name="delegate", description="delegate a task")],
        max_iterations=4,
    )

def test_subagent_tool_folds_child_tokens():
    child = _agent("child", "child-model")
    parent = _supervisor(child)
    _drain(parent)

    assert parent.total_prompt_tokens == 30
    assert parent.total_completion_tokens == 15
    assert parent.total_reasoning_tokens == 6
    assert parent.tokens_by_role_model[("sup", "parent-model")]["turns"] == 2
    assert parent.tokens_by_role_model[("child", "child-model")] == {
        "prompt": 10, "completion": 5, "reasoning": 2, "cached": 0, "turns": 1,
    }

def test_subagent_tool_no_double_count_on_reuse():
    child = _agent("child", "child-model")
    parent = _supervisor(child)
    _drain(parent)
    _drain(parent)

    assert parent.tokens_by_role_model[("child", "child-model")]["turns"] == 2
    assert parent.total_prompt_tokens == 60

def test_write_token_report(tmp_path):
    p = ParallelAgent(
        name="P",
        agents=[_agent("prover", "goedel-v2"), _agent("reviewer", "opus")],
        strategy="wait_for_all",
    )
    _drain(p)
    out = tmp_path / "sub" / "report.json"
    written = write_token_report(p.tokens_by_role_model, out, run_id="eval-1")
    assert written == out
    data = json.loads(out.read_text())
    assert data["run_id"] == "eval-1"
    assert data["totals"] == {
        "prompt": 20, "completion": 10, "reasoning": 4, "cached": 0, "turns": 2, "runs": 0,
    }
    assert {r["model"] for r in data["by_role_model"]} == {"goedel-v2", "opus"}
