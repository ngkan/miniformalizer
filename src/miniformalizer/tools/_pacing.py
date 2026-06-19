from __future__ import annotations

import asyncio
import functools
from typing import Any, Callable

DEFAULT_TOOL_DELAY: float = 0.5

def with_delay(fn: Callable[..., Any], *, seconds: float = DEFAULT_TOOL_DELAY) -> Callable[..., Any]:

    if asyncio.iscoroutinefunction(fn):
        @functools.wraps(fn)
        async def async_wrapper(*args: Any, **kwargs: Any) -> Any:
            await asyncio.sleep(seconds)
            return await fn(*args, **kwargs)
        return async_wrapper

    @functools.wraps(fn)
    async def sync_wrapper(*args: Any, **kwargs: Any) -> Any:
        await asyncio.sleep(seconds)
        return fn(*args, **kwargs)
    return sync_wrapper
