from __future__ import annotations

import asyncio
from typing import AsyncIterator

import pytest

from miniformalizer.agent_sdk.agent import BaseAgent, ParallelAgent
from miniformalizer.agent_sdk.events import (
    AgentEvent,
    AssistantMessage,
    Final,
    IterationStart,
)
from miniformalizer.agent_sdk.session import Session

class FakeAgent(BaseAgent):


    def __init__(
        self,
        name: str,
        *,
        final_text: str = "done",
        delay: float = 0.0,
        raise_exc: BaseException | None = None,
        cancellation_log: list[str] | None = None,
        concurrency_tracker: dict | None = None,
        final_is_error: bool = False,
        final_error_kind: str | None = None,
    ) -> None:
        super().__init__()
        self.observer = None
        self.name = name
        self.final_text = final_text
        self.delay = delay
        self.raise_exc = raise_exc
        self.cancellation_log = cancellation_log
        self.concurrency_tracker = concurrency_tracker
        self.final_is_error = final_is_error
        self.final_error_kind = final_error_kind

    async def run(
        self,
        prompt: str,
        *,
        session: Session | None = None,
    ) -> AsyncIterator[AgentEvent]:
        tracker = self.concurrency_tracker
        if tracker is not None:
            tracker["live"] = tracker.get("live", 0) + 1
            tracker["peak"] = max(tracker.get("peak", 0), tracker["live"])
        try:
            yield IterationStart(author=self.name, iteration=1)
            if self.delay:
                await asyncio.sleep(self.delay)
            yield AssistantMessage(author=self.name, text=f"working on {prompt}")
            if self.raise_exc is not None:
                raise self.raise_exc
            yield Final(
                author=self.name,
                text=self.final_text,
                is_error=self.final_is_error,
                error_kind=self.final_error_kind,
            )
        except asyncio.CancelledError:
            if self.cancellation_log is not None:
                self.cancellation_log.append(self.name)
            raise
        finally:
            if tracker is not None:
                tracker["live"] -= 1

async def _collect(agent: ParallelAgent, prompt: str) -> tuple[list[AgentEvent], Session]:
    session = Session()
    events: list[AgentEvent] = []
    async for ev in agent.run(prompt, session=session):
        events.append(ev)
    return events, session

def _final(events: list[AgentEvent]) -> Final:
    finals = [ev for ev in events if isinstance(ev, Final)]
    assert len(finals) == 1, f"expected exactly one Final, got {len(finals)}"
    return finals[0]

def test_wait_for_all_aggregates_all_subagents():
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent("a", final_text="alpha"),
            FakeAgent("b", final_text="beta"),
            FakeAgent("c", raise_exc=RuntimeError("boom")),
        ],
        strategy="wait_for_all",
    )
    events, _session = asyncio.run(_collect(parallel, "task"))

    final = _final(events)
    assert "[a] alpha" in final.text
    assert "[b] beta" in final.text
    assert "[c] ERROR: boom" in final.text

    starts = [ev for ev in events if isinstance(ev, IterationStart)]
    assert len(starts) == 1
    assert starts[0].author == "parallel"

    msg_authors = {ev.author for ev in events if isinstance(ev, AssistantMessage)}
    assert msg_authors == {"a", "b", "c"}

def test_wait_for_all_successful_drops_failed():
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent("a", final_text="alpha"),
            FakeAgent("bad", raise_exc=RuntimeError("oops")),
        ],
        strategy="wait_for_all_successful",
    )
    events, _ = asyncio.run(_collect(parallel, "task"))
    final = _final(events)
    assert "[a] alpha" in final.text
    assert "bad" not in final.text

def test_wait_for_first_success_cancels_remaining():
    cancelled: list[str] = []
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent("fast", final_text="winner", delay=0.0),
            FakeAgent(
                "slow1", final_text="late", delay=5.0, cancellation_log=cancelled
            ),
            FakeAgent(
                "slow2", final_text="late", delay=5.0, cancellation_log=cancelled
            ),
        ],
        strategy="wait_for_first_success",
    )
    events, _ = asyncio.run(_collect(parallel, "task"))
    final = _final(events)
    assert final.text == "[fast] winner"
    assert set(cancelled) == {"slow1", "slow2"}

def test_wait_for_first_success_returns_empty_when_all_falsy():
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent("a", final_text=""),
            FakeAgent("b", final_text="   "),
        ],
        strategy="wait_for_first_success",
    )
    events, _ = asyncio.run(_collect(parallel, "task"))
    final = _final(events)
    assert final.text == ""

def test_wait_until_first_failure_falsy_cancels_rest():
    cancelled: list[str] = []
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent("falsy", final_text=""),
            FakeAgent(
                "slow", final_text="later", delay=5.0, cancellation_log=cancelled
            ),
        ],
        strategy="wait_until_first_failure_or_all_success",
    )
    events, _ = asyncio.run(_collect(parallel, "task"))
    final = _final(events)
    assert "[falsy]" in final.text
    assert "slow" in cancelled

def test_wait_until_first_failure_all_success():
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent("a", final_text="alpha"),
            FakeAgent("b", final_text="beta"),
        ],
        strategy="wait_until_first_failure_or_all_success",
    )
    events, _ = asyncio.run(_collect(parallel, "task"))
    final = _final(events)
    assert "[a] alpha" in final.text
    assert "[b] beta" in final.text

def test_custom_is_success_predicate():
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent("a", final_text="reject"),
            FakeAgent("b", final_text="ACCEPT-ME", delay=0.1),
        ],
        strategy="wait_for_first_success",
        is_success=lambda f: f.text.startswith("ACCEPT"),
    )
    events, _ = asyncio.run(_collect(parallel, "task"))
    final = _final(events)
    assert final.text == "[b] ACCEPT-ME"

def test_max_concurrent_serializes_execution():
    tracker: dict = {"live": 0, "peak": 0}
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent(
                f"a{i}", final_text=str(i), delay=0.05, concurrency_tracker=tracker
            )
            for i in range(4)
        ],
        strategy="wait_for_all",
        max_concurrent=1,
    )
    asyncio.run(_collect(parallel, "task"))
    assert tracker["peak"] == 1

def test_max_concurrent_allows_parallel_execution():
    tracker: dict = {"live": 0, "peak": 0}
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent(
                f"a{i}", final_text=str(i), delay=0.05, concurrency_tracker=tracker
            )
            for i in range(4)
        ],
        strategy="wait_for_all",
        max_concurrent=4,
    )
    asyncio.run(_collect(parallel, "task"))
    assert tracker["peak"] >= 2

def test_escalate_flag_propagates_to_parent_session():
    class EscalatingAgent(FakeAgent):
        async def run(self, prompt, *, session=None):
            assert session is not None
            session.state["_escalate"] = True
            async for ev in super().run(prompt, session=session):
                yield ev

    parallel = ParallelAgent(
        name="parallel",
        agents=[
            EscalatingAgent("a", final_text="done"),
            FakeAgent("b", final_text="other"),
        ],
        strategy="wait_for_all",
    )
    _, session = asyncio.run(_collect(parallel, "task"))
    assert session.state.get("_escalate") is True

def test_empty_agents_rejected():
    with pytest.raises(ValueError):
        ParallelAgent(name="parallel", agents=[], strategy="wait_for_all")

def test_unknown_strategy_rejected():
    with pytest.raises(ValueError):
        ParallelAgent(
            name="parallel",
            agents=[FakeAgent("a")],
            strategy="not-a-strategy",
        )

def test_default_is_success_treats_is_error_as_failure():
    cancelled: list[str] = []
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent(
                "errored",
                final_text="ran out of budget",
                final_is_error=True,
                final_error_kind="max_iterations",
            ),
            FakeAgent("good", final_text="real answer", delay=0.05),
        ],
        strategy="wait_for_first_success",

    )

    events, _ = asyncio.run(_collect(parallel, "task"))
    final = _final(events)
    assert final.text == "[good] real answer"

def test_aggregator_marks_errored_subagent_finals():
    parallel = ParallelAgent(
        name="parallel",
        agents=[
            FakeAgent("ok", final_text="alpha"),
            FakeAgent(
                "bad",
                final_text="(max_iterations reached)",
                final_is_error=True,
                final_error_kind="max_iterations",
            ),
        ],
        strategy="wait_for_all",
    )
    events, _ = asyncio.run(_collect(parallel, "task"))
    final = _final(events)
    assert "[ok] alpha" in final.text
    assert "[bad] ERROR(max_iterations) (max_iterations reached)" in final.text

    assert final.is_error is False
