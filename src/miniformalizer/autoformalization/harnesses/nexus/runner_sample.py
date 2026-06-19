from __future__ import annotations

import asyncio
import shutil
import uuid
from dataclasses import dataclass
from pathlib import Path

from ....agent_sdk.session import Session
from ....tasks import TaskPool
from ...common.lean_checker import ServerPool
from .agents.prover import ProverSubagent, build_nexus_prover
from .population import Population
from .utils import ts_slug as _ts_slug

@dataclass
class SampleResult:
    solved: bool
    n_provers: int
    n_solved: int
    solved_attempts: list[int]
    winning_attempt: int | None
    winning_sketch_path: Path | None
    attempts: list["AttemptOutcome"]

    archive_path: Path | None = None

    @property
    def success_rate(self) -> float:

        return self.n_solved / self.n_provers if self.n_provers else 0.0

    @property
    def total_episodes(self) -> int:

        return sum(a.episodes_used or 0 for a in self.attempts)

@dataclass
class AttemptOutcome:
    attempt: int
    task_id: str
    sketch_copy: Path
    solved: bool
    episodes_used: int | None
    error: str | None

    def __bool__(self) -> bool:
        return self.solved

def solve_sketch_sample(
    sketch_path: str | Path,
    *,
    project_dir: str | Path,
    pantograph_project_dir: str | Path | None = None,
    workdir: str | Path | None = None,
    n_provers: int = 4,
    concurrency: int | None = None,
    n_lean_servers: int | None = None,
    max_episodes: int = 1,
    turns_per_episode: int = 30,
    model: str | None = None,
    timeout: float | None = None,
    per_prover_timeout: float | None = None,
    per_episode_timeout: float | None = None,
    observer: object | None = None,
    archive: bool = True,
) -> SampleResult:

    src = Path(sketch_path).resolve()
    proj = Path(project_dir).resolve()
    pantograph_proj = (
        Path(pantograph_project_dir).resolve()
        if pantograph_project_dir is not None
        else proj
    )
    work_root = Path(
        workdir or proj.parent / ".miniformalizer" / "nexus" / _ts_slug("sample")
    ).resolve()
    work_root.mkdir(parents=True, exist_ok=True)

    conc = n_provers if concurrency is None else max(1, min(concurrency, n_provers))

    m = min(conc, 4) if n_lean_servers is None else max(1, min(n_lean_servers, conc))

    archive_pop: Population | None = None
    archive_dir: Path | None = None
    archive_path: Path | None = None
    if archive:
        archive_path = work_root / "population.db"
        archive_dir = work_root / "archive"
        archive_pop = Population(archive_path)

    run_id = uuid.uuid4().hex[:6]
    copies: list[Path] = []
    agents: list[ProverSubagent] = []
    for i in range(1, n_provers + 1):
        copy_dir = work_root / f"attempt-{i:03d}"
        copy_dir.mkdir(parents=True, exist_ok=True)
        copy = copy_dir / src.name
        shutil.copy2(src, copy)
        copies.append(copy)
        agents.append(
            build_nexus_prover(
                sketch_path=copy,
                project_dir=proj,
                model=model,
                max_episodes=max_episodes,
                episode_timeout=per_episode_timeout,
                turns_per_episode=turns_per_episode,
                observer=observer,
                archive=archive_pop,
                archive_dir=archive_dir,
                archive_label=f"attempt-{i:03d}",
                name=f"NexusProver-{run_id}-{i:03d}",
            )
        )

    outcomes: dict[int, AttemptOutcome] = {}

    batch_id = work_root.name

    async def _worker(idx: int) -> AttemptOutcome | None:
        attempt = idx + 1
        copy = copies[idx]
        prover = agents[idx]
        task_id = f"attempt-{attempt:03d}"
        episodes = 0
        try:

            sess = Session()
            sess.state["session_id"] = f"{batch_id}-{task_id}"
            sess.state["_mlflow_new_trace"] = True

            async def _drain() -> None:
                async for _ in prover.run("", session=sess):
                    pass

            if per_prover_timeout is not None:
                await asyncio.wait_for(_drain(), per_prover_timeout)
            else:
                await _drain()
            episodes = sess.state.get("_nexus_episodes_used", 0)
            if sess.state.get("_nexus_solved", False):
                won = AttemptOutcome(
                    attempt=attempt,
                    task_id=task_id,
                    sketch_copy=copy,
                    solved=True,
                    episodes_used=episodes,
                    error=None,
                )
                outcomes[attempt] = won
                return won
            return None
        except asyncio.TimeoutError:

            episodes = sess.state.get("_nexus_episodes_used", episodes)
            outcomes[attempt] = AttemptOutcome(
                attempt=attempt,
                task_id=task_id,
                sketch_copy=copy,
                solved=False,
                episodes_used=episodes,
                error=f"PerProverTimeout: exceeded {per_prover_timeout:.0f}s",
            )
            return None
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            outcomes[attempt] = AttemptOutcome(
                attempt=attempt,
                task_id=task_id,
                sketch_copy=copy,
                solved=False,
                episodes_used=episodes,
                error=f"{type(exc).__name__}: {exc}",
            )
            return None
        finally:
            outcomes.setdefault(
                attempt,
                AttemptOutcome(
                    attempt=attempt,
                    task_id=task_id,
                    sketch_copy=copy,
                    solved=False,
                    episodes_used=episodes,
                    error=None,
                ),
            )

    async def _run() -> SampleResult:
        server_pool = ServerPool.for_source(
            pantograph_proj, src.read_text(), max_size=m
        )
        for prover in agents:
            prover._pool = server_pool

        pool = TaskPool(max_concurrent=conc)
        tasks = [
            pool.submit(_worker, i, name=f"attempt-{i + 1:03d}")
            for i in range(n_provers)
        ]

        try:
            waiter = asyncio.gather(*tasks, return_exceptions=True)
            if timeout is not None:
                await asyncio.wait_for(waiter, timeout)
            else:
                await waiter
        except asyncio.TimeoutError:
            pass
        finally:
            for tk in tasks:
                tk.cancel()
            await asyncio.gather(*tasks, return_exceptions=True)
            await server_pool.close_all()

        attempts = [outcomes[a] for a in sorted(outcomes)]
        solved_attempts = [a.attempt for a in attempts if a.solved]
        winner = next((a for a in attempts if a.solved), None)
        return SampleResult(
            solved=bool(solved_attempts),
            n_provers=n_provers,
            n_solved=len(solved_attempts),
            solved_attempts=solved_attempts,
            winning_attempt=winner.attempt if winner else None,
            winning_sketch_path=winner.sketch_copy if winner else None,
            attempts=attempts,
            archive_path=archive_path,
        )

    try:
        return asyncio.run(_run())
    finally:
        if archive_pop is not None:
            archive_pop.close()
