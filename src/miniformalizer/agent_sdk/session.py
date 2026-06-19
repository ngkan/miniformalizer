from __future__ import annotations

import json
from collections.abc import Callable
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, ContextManager, Iterator

RunScope = Callable[["Session"], ContextManager]

_DEFAULT_RUN_SCOPES: list[RunScope] = []

def register_run_scope(factory: RunScope) -> None:

    _DEFAULT_RUN_SCOPES.append(factory)

@dataclass
class Session:


    messages: list[dict] = field(default_factory=list)
    state: dict[str, Any] = field(default_factory=dict)
    trace_id: str | None = None
    span_id: str | None = None
    run_scopes: list[RunScope] = field(
        default_factory=lambda: list(_DEFAULT_RUN_SCOPES)
    )

    @contextmanager
    def enter_run_scope(self) -> Iterator[None]:

        with ExitStack() as stack:
            for factory in self.run_scopes:
                try:
                    stack.enter_context(factory(self))
                except Exception:
                    pass
            yield

    def append(self, message: dict) -> None:
        self.messages.append(message)

    def to_jsonl(self, path: str | Path) -> None:

        path = Path(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        with open(path, "w") as f:
            for msg in self.messages:
                f.write(json.dumps(msg, default=str) + "\n")

    @classmethod
    def from_jsonl(cls, path: str | Path) -> Session:

        path = Path(path)
        messages: list[dict] = []
        state: dict[str, Any] = {}
        if path.exists():
            with open(path) as f:
                for line in f:
                    line = line.strip()
                    if not line:
                        continue
                    obj = json.loads(line)
                    if isinstance(obj, dict) and "_session_state" in obj:
                        state = obj["_session_state"]
                    else:
                        messages.append(obj)
        return cls(messages=messages, state=state)

@dataclass
class ToolContext:


    session: Session
    escalate: bool = False

    @property
    def state(self) -> dict[str, Any]:
        return self.session.state

    @property
    def trace_id(self) -> str | None:
        return self.session.trace_id

    @property
    def span_id(self) -> str | None:
        return self.session.span_id
