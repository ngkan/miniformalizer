from __future__ import annotations

from .events import Final
from .session import ToolContext

class Callbacks:


    async def before_agent(self, ctx: ToolContext, prompt: str) -> Final | None:

        return None

    async def after_agent(self, ctx: ToolContext, final: Final) -> Final | None:

        return None

    async def before_model(
        self, ctx: ToolContext, query: list[dict]
    ) -> list[dict] | None:

        return None

    async def after_model(self, ctx: ToolContext, message: dict) -> dict | None:

        return None

    async def before_tool(
        self, ctx: ToolContext, name: str, args: dict
    ) -> str | None:

        return None

    async def after_tool(
        self, ctx: ToolContext, name: str, args: dict, result: str, is_error: bool
    ) -> str | None:

        return None

__all__ = ["Callbacks"]
