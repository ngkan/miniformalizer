from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

@dataclass
class TextDeltaChunk:

    text: str

@dataclass
class ReasoningDeltaChunk:

    text: str

@dataclass
class ToolCallDeltaChunk:

    index: int
    call_id: str | None
    name: str | None
    arguments: str

@dataclass
class UsageChunk:

    prompt_tokens: int = 0
    completion_tokens: int = 0
    reasoning_tokens: int = 0
    cached_tokens: int = 0

@dataclass
class StopChunk:

    reason: str

LlmChunk = TextDeltaChunk | ReasoningDeltaChunk | ToolCallDeltaChunk | UsageChunk | StopChunk

@dataclass
class IterationStart:

    author: str
    iteration: int
    chat_turn: bool = True

@dataclass
class AssistantMessage:

    author: str
    text: str
    tool_calls: list["ToolCall"] = field(default_factory=list)
    reasoning: str | None = None

@dataclass
class ToolCall:

    author: str
    call_id: str
    name: str
    arguments: dict[str, Any]

@dataclass
class ToolResult:

    author: str
    call_id: str
    name: str
    response: Any
    is_error: bool = False

@dataclass
class Usage:

    author: str
    prompt_tokens: int = 0
    completion_tokens: int = 0
    reasoning_tokens: int = 0
    cached_tokens: int = 0
    model: str | None = None

@dataclass
class Final:

    author: str
    text: str
    is_error: bool = False
    error_kind: str | None = None
    escalate: bool = False

AgentEvent = (
    IterationStart
    | AssistantMessage
    | ToolCall
    | ToolResult
    | Usage
    | Final
)

Event = AgentEvent | LlmChunk
