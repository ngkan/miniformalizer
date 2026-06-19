from __future__ import annotations

from typing import Any
import inspect
import typing as t
from dataclasses import dataclass

_TOOL_CONTEXT_PARAM = "tool_context"

@dataclass
class Tool:


    name: str
    description: str
    schema: dict
    fn: t.Callable[..., t.Any]
    _injects_context: bool = False

    async def run(self, arguments: dict[str, t.Any], context: t.Any = None) -> t.Any:

        kwargs = dict(arguments)
        if self._injects_context and context is not None:
            kwargs[_TOOL_CONTEXT_PARAM] = context
        result = self.fn(**kwargs)
        if inspect.isawaitable(result):
            result = await result
        return result

ToolList = list[Any]