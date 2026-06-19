from __future__ import annotations

import asyncio
import json

from miniformalizer.agent_sdk.events import (
    AssistantMessage,
    Final,
    LlmChunk,
    StopChunk,
    TextDeltaChunk,
    ToolCall,
    ToolCallDeltaChunk,
    UsageChunk,
)
from miniformalizer.agent_sdk.agent import Agent
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse

class _ChunkingLLM(LLMBackend):


    def __init__(self) -> None:
        self.calls = 0

    async def complete(self, messages, tools=None, **kwargs) -> LLMResponse:
        raise AssertionError("complete() should not be called when stream() is overridden")

    async def stream(self, messages, tools=None, **kwargs):
        self.calls += 1
        if self.calls == 1:

            yield ToolCallDeltaChunk(index=0, call_id="call_x", name=None, arguments="")
            yield ToolCallDeltaChunk(index=0, call_id=None, name="add", arguments="")
            yield ToolCallDeltaChunk(index=0, call_id=None, name=None, arguments='{"a": 2,')
            yield ToolCallDeltaChunk(index=0, call_id=None, name=None, arguments=' "b": 3}')
            yield UsageChunk(prompt_tokens=10, completion_tokens=4)
            yield StopChunk(reason="tool_calls")
        else:
            for piece in ["The ", "answer ", "is ", "5."]:
                yield TextDeltaChunk(text=piece)
            yield UsageChunk(prompt_tokens=20, completion_tokens=8)
            yield StopChunk(reason="stop")

def add(a: int, b: int) -> int:

    return a + b

async def _run_chunk_assembly() -> None:
    agent = Agent(
        name="streamer",
        instruction="Use add when needed.",
        llm=_ChunkingLLM(),
        tools=[add],
        max_iterations=4,
    )

    assistant_msgs: list[AssistantMessage] = []
    final_text: str | None = None

    async for ev in agent.run("What is 2 + 3?"):

        assert not isinstance(ev, LlmChunk), f"run() leaked a chunk: {ev!r}"
        if isinstance(ev, AssistantMessage):
            assistant_msgs.append(ev)
        elif isinstance(ev, Final):
            final_text = ev.text

    assert len(assistant_msgs) == 2, f"expected 2 assistant turns, got {len(assistant_msgs)}"

    first = assistant_msgs[0]
    assert first.text == ""
    assert len(first.tool_calls) == 1
    tc: ToolCall = first.tool_calls[0]
    assert tc.call_id == "call_x"
    assert tc.name == "add"
    assert tc.arguments == {"a": 2, "b": 3}

    second = assistant_msgs[1]
    assert second.text == "The answer is 5."
    assert second.tool_calls == []
    assert final_text == "The answer is 5."

async def _run_stream_interleaves_chunks() -> None:
    agent = Agent(
        name="streamer",
        instruction="Use add when needed.",
        llm=_ChunkingLLM(),
        tools=[add],
        max_iterations=4,
    )

    chunks: list[LlmChunk] = []
    text_chunks: list[str] = []
    saw_assistant = False

    async for item in agent.stream("What is 2 + 3?"):
        if isinstance(item, LlmChunk):
            chunks.append(item)
            if isinstance(item, TextDeltaChunk):
                text_chunks.append(item.text)
        elif isinstance(item, AssistantMessage):
            saw_assistant = True

    assert saw_assistant, "stream() should still emit AssistantMessage events"
    assert text_chunks == ["The ", "answer ", "is ", "5."], text_chunks

    assert any(isinstance(c, ToolCallDeltaChunk) for c in chunks)
    assert sum(isinstance(c, StopChunk) for c in chunks) == 2
    assert sum(isinstance(c, UsageChunk) for c in chunks) == 2

def test_chunks_assemble_into_assistant_message() -> None:
    asyncio.run(_run_chunk_assembly())

def test_stream_interleaves_chunks_and_events() -> None:
    asyncio.run(_run_stream_interleaves_chunks())

if __name__ == "__main__":
    test_chunks_assemble_into_assistant_message()
    test_stream_interleaves_chunks_and_events()
    print("ok")
