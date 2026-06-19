from __future__ import annotations

import asyncio
import logging
from contextlib import asynccontextmanager
from pathlib import Path

from .pantograph_io import create_server_for_source, imports_for_source

_log = logging.getLogger(__name__)

class ServerPool:


    def __init__(
        self,
        project_dir: str | Path,
        imports: list[str],
        max_size: int,
        server_timeout: int | None = None,
    ) -> None:
        self._project_dir = str(project_dir)
        self._imports = list(imports)
        self._max_size = max(1, int(max_size))

        self._server_timeout = server_timeout
        self._idle: asyncio.Queue = asyncio.Queue()
        self._all: list[object] = []
        self._created = 0
        self._created_peak = 0
        self._reuses = 0

    @classmethod
    def for_source(
        cls,
        project_dir: str | Path,
        src: str,
        max_size: int,
        server_timeout: int | None = None,
    ) -> "ServerPool":

        return cls(
            project_dir, imports_for_source(src), max_size, server_timeout=server_timeout
        )

    @property
    def imports(self) -> list[str]:
        return list(self._imports)

    @property
    def servers_created(self) -> int:

        return self._created

    @property
    def reuses(self) -> int:

        return self._reuses

    async def acquire(self) -> object | None:


        if not self._idle.empty():
            self._reuses += 1
            return self._idle.get_nowait()

        if self._created < self._max_size:
            self._created += 1
            try:
                kwargs = (
                    {} if self._server_timeout is None
                    else {"timeout": self._server_timeout}
                )
                server = await create_server_for_source(
                    self._project_dir, _src_for(self._imports), **kwargs
                )
            except Exception:
                self._created -= 1
                _log.warning("ServerPool: failed to create server", exc_info=True)

                return None
            self._all.append(server)
            self._created_peak = max(self._created_peak, self._created)
            return server

        if not self._all:
            return None
        return await self._idle.get()

    async def release(self, server: object | None) -> None:

        if server is None:
            return
        self._idle.put_nowait(server)

    @asynccontextmanager
    async def lease(self):

        server = await self.acquire()
        try:
            yield server
        finally:
            await self.release(server)

    async def close_all(self) -> None:

        servers, self._all = self._all, []

        while not self._idle.empty():
            try:
                self._idle.get_nowait()
            except asyncio.QueueEmpty:
                break
        for server in servers:
            await _cleanup_server(server)
        _log.info(
            "ServerPool closed: created=%d (peak concurrent=%d), reuses=%d",
            self._created, self._created_peak, self._reuses,
        )

def _src_for(imports: list[str]) -> str:

    return "\n".join(f"import {m}" for m in imports) + "\n"

async def _cleanup_server(server: object) -> None:

    proc = getattr(server, "proc", None)

    for name in ("cleanup", "close", "_close"):
        fn = getattr(server, name, None)
        if fn is None:
            continue
        try:
            result = fn()
            if hasattr(result, "__await__"):
                await result
        except Exception:
            pass
        break

    if proc is None:
        return
    try:
        if proc.returncode is None:
            proc.kill()
        await proc.wait()
    except ProcessLookupError:
        pass
    except Exception:
        pass
