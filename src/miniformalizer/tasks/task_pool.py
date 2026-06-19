from __future__ import annotations

import asyncio
import traceback
from typing import Any, Optional

from loguru import logger

class TaskPool:


    def __init__(self, max_concurrent: Optional[int] = None) -> None:
        if max_concurrent is not None and max_concurrent < 1:
            raise ValueError("max_concurrent must be >= 1")
        self.max_concurrent = max_concurrent
        self._semaphore = asyncio.Semaphore(max_concurrent) if max_concurrent else None
        self._tasks: list[asyncio.Task] = []

    def submit(
        self,
        coro_fn: Any,
        /,
        *args: Any,
        name: Optional[str] = None,
        **kwargs: Any,
    ) -> asyncio.Task:

        if self._semaphore is not None:
            async def _guarded() -> Any:
                async with self._semaphore:
                    return await coro_fn(*args, **kwargs)
            task = asyncio.create_task(_guarded(), name=name)
        else:
            task = asyncio.create_task(coro_fn(*args, **kwargs), name=name)

        self._tasks.append(task)
        logger.debug("submitted job: {}", task.get_name())
        return task

    async def wait_for_all(self) -> list[tuple[str, Any]]:

        if not self._tasks:
            return []
        results: list[tuple[str, Any]] = []
        try:
            gathered = await asyncio.gather(*self._tasks, return_exceptions=True)
            for task, outcome in zip(self._tasks, gathered):
                name = task.get_name()
                if isinstance(outcome, Exception):
                    logger.debug("job '{}' failed: {}", name, outcome)
                else:
                    logger.debug("job '{}' finished", name)
                results.append((name, outcome))
            logger.debug("all {} jobs completed", len(self._tasks))
            return results
        finally:
            self._tasks.clear()

    async def wait_for_all_successful(self) -> list[tuple[str, Any]]:

        all_results = await self.wait_for_all()
        successful = [
            (name, result)
            for name, result in all_results
            if not isinstance(result, Exception)
        ]
        logger.debug(
            "{}/{} jobs succeeded", len(successful), len(all_results)
        )
        return successful

    async def wait_for_first_success(self) -> Any:

        if not self._tasks:
            return None

        pending = set(self._tasks)
        try:
            while pending:
                done, pending = await asyncio.wait(
                    pending, return_when=asyncio.FIRST_COMPLETED
                )
                for task in done:
                    name = task.get_name()
                    try:
                        result = await task
                        logger.debug("job '{}' finished", name)
                        if result:
                            logger.debug("truthy result from '{}'; cancelling rest", name)
                            for t in pending:
                                t.cancel()
                            return result
                    except asyncio.CancelledError:
                        logger.debug("job '{}' cancelled", name)
                    except Exception as exc:
                        logger.debug("job '{}' raised: {}", name, exc)
                        logger.warning("job failed in pool | name={} exc={}: {}", name, type(exc).__name__, exc)
                        traceback.print_exc()
            logger.debug("no truthy result found")
            return None
        finally:
            self._cancel_and_clear()

    async def wait_until_first_failure_or_all_success(
        self,
    ) -> list[tuple[str, Any]]:

        if not self._tasks:
            return []

        pending = set(self._tasks)
        successful: list[tuple[str, Any]] = []
        try:
            while pending:
                done, pending = await asyncio.wait(
                    pending, return_when=asyncio.FIRST_COMPLETED
                )
                for task in done:
                    name = task.get_name()
                    try:
                        result = await task
                        if not result:
                            logger.debug("first failure from '{}'; cancelling rest", name)
                            for t in pending:
                                t.cancel()
                            return [(name, result)]
                        successful.append((name, result))
                        logger.debug("job '{}' succeeded", name)
                    except asyncio.CancelledError:
                        logger.debug("job '{}' cancelled", name)
                    except Exception as exc:
                        logger.debug("first failure (exception) from '{}': {}", name, exc)
                        traceback.print_exc()
                        for t in pending:
                            t.cancel()
                        return [(name, exc)]
            logger.debug("all {} jobs succeeded", len(successful))
            return successful
        finally:
            self._cancel_and_clear()

    def cancel_all(self) -> None:

        self._cancel_and_clear()

    def _cancel_and_clear(self) -> None:
        for task in self._tasks:
            if not task.done() and not task.cancelling():
                task.cancel()
        self._tasks.clear()

    def __len__(self) -> int:
        return len(self._tasks)
