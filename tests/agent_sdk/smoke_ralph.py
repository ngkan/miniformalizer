from __future__ import annotations

import asyncio
import json
import tempfile
from pathlib import Path

from miniformalizer.agent_sdk.agent import Agent, LoopAgent
from miniformalizer.agent_sdk.events import Final, IterationStart
from miniformalizer.agent_sdk.llm import LLMBackend, LLMResponse
from miniformalizer.agent_sdk.events import UsageChunk
from miniformalizer.agent_sdk.session import ToolContext

class _OneShotLLM(LLMBackend):


    def __init__(self) -> None:
        self.calls = 0

    async def complete(
        self,
        messages: list[dict],
        tools: list[dict] | None = None,
        **kwargs,
    ) -> LLMResponse:
        self.calls += 1

        if self.calls % 2 == 1:
            msg = {
                "role": "assistant",
                "content": None,
                "tool_calls": [
                    {
                        "id": f"call_{self.calls}",
                        "type": "function",
                        "function": {
                            "name": "bump_counter",
                            "arguments": json.dumps({}),
                        },
                    }
                ],
            }
        else:
            msg = {"role": "assistant", "content": "bumped"}
        return LLMResponse(
            message=msg,
            usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
        )

def test_ralph_loop_stops_on_done_file() -> None:
    async def go() -> None:
        with tempfile.TemporaryDirectory() as tmp:
            workdir = Path(tmp)
            scratch = workdir / "ticks.txt"
            done_file = workdir / "DONE"
            target = 3

            def bump_counter() -> str:

                ticks = scratch.read_text().splitlines() if scratch.exists() else []
                ticks.append("x")
                scratch.write_text("\n".join(ticks))
                if len(ticks) >= target:
                    done_file.write_text("done")
                return f"ticks={len(ticks)}"

            worker = Agent(
                name="bumper",
                instruction="Call bump_counter once.",
                llm=_OneShotLLM(),
                tools=[bump_counter],
                max_iterations=4,
            )

            ralph = LoopAgent(
                name="ralph",
                worker=worker,
                max_iterations=10,
                on_iteration_end=lambda session, i, final: done_file.exists(),
            )

            iteration_starts = 0
            final_text = None
            async for ev in ralph.run("bump it"):
                if isinstance(ev, IterationStart) and ev.author == "ralph":
                    iteration_starts += 1
                elif isinstance(ev, Final) and ev.author == "ralph":
                    final_text = ev.text

            assert done_file.exists(), "ralph never produced the DONE sentinel"
            assert scratch.read_text().count("x") == target, scratch.read_text()
            assert iteration_starts == target, (
                f"expected {target} iterations, got {iteration_starts}"
            )
            assert final_text is not None

    asyncio.run(go())

def test_ralph_loop_stops_on_escalate() -> None:


    async def go() -> None:
        def quit_now(tool_context: ToolContext) -> str:

            tool_context.escalate = True
            return "stopping"

        class _QuitLLM(LLMBackend):
            def __init__(self) -> None:
                self.calls = 0

            async def complete(self, messages, tools=None, **kwargs):
                self.calls += 1
                if self.calls % 2 == 1:
                    msg = {
                        "role": "assistant",
                        "content": None,
                        "tool_calls": [{
                            "id": f"c{self.calls}",
                            "type": "function",
                            "function": {
                                "name": "quit_now",
                                "arguments": "{}",
                            },
                        }],
                    }
                else:
                    msg = {"role": "assistant", "content": "ok"}
                return LLMResponse(
                    message=msg,
                    usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
                )

        worker = Agent(
            name="quitter",
            instruction="Call quit_now.",
            llm=_QuitLLM(),
            tools=[quit_now],
            max_iterations=4,
        )
        ralph = LoopAgent(
            name="ralph",
            worker=worker,
            max_iterations=10,
        )

        iters = 0
        async for ev in ralph.run("quit"):
            if isinstance(ev, IterationStart) and ev.author == "ralph":
                iters += 1

        assert iters == 1, f"escalate should end after first iter, got {iters}"

    asyncio.run(go())

def test_ralph_loop_rereads_prompt_file() -> None:


    async def go() -> None:
        with tempfile.TemporaryDirectory() as tmp:
            workdir = Path(tmp)
            prompt_file = workdir / "PROMPT.md"
            seen_prompts: list[str] = []

            prompt_file.write_text("iter-1")

            def record_and_advance(tool_context: ToolContext) -> str:

                last_user = next(
                    (m["content"] for m in reversed(tool_context.session.messages)
                     if m.get("role") == "user"),
                    None,
                )
                if last_user is not None:
                    seen_prompts.append(last_user)
                next_idx = len(seen_prompts) + 1
                if next_idx <= 3:
                    prompt_file.write_text(f"iter-{next_idx}")
                else:
                    tool_context.escalate = True
                return "ok"

            class _LLM(LLMBackend):
                def __init__(self) -> None:
                    self.calls = 0

                async def complete(self, messages, tools=None, **kwargs):
                    self.calls += 1
                    if self.calls % 2 == 1:
                        msg = {
                            "role": "assistant",
                            "content": None,
                            "tool_calls": [{
                                "id": f"c{self.calls}",
                                "type": "function",
                                "function": {
                                    "name": "record_and_advance",
                                    "arguments": "{}",
                                },
                            }],
                        }
                    else:
                        msg = {"role": "assistant", "content": "ok"}
                    return LLMResponse(
                        message=msg,
                        usage=UsageChunk(prompt_tokens=1, completion_tokens=1),
                    )

            worker = Agent(
                name="recorder",
                instruction="Call record_and_advance.",
                llm=_LLM(),
                tools=[record_and_advance],
                max_iterations=4,
            )

            ralph = LoopAgent(
                name="ralph",
                worker=worker,
                build_prompt=lambda prompt, carryover, i: prompt_file.read_text(),
                max_iterations=10,
            )

            async for _ in ralph.run("ignored-fallback"):
                pass

            assert seen_prompts == ["iter-1", "iter-2", "iter-3"], seen_prompts

    asyncio.run(go())

if __name__ == "__main__":
    test_ralph_loop_stops_on_done_file()
    test_ralph_loop_stops_on_escalate()
    test_ralph_loop_rereads_prompt_file()
    print("ok")
