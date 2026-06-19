from __future__ import annotations

import asyncio
import shutil
from dataclasses import dataclass, field
from pathlib import Path

from .population import (
    Population,
    compute_elo_from_rankings,
    p_ucb_select,
    seed_population,
    thompson_select,
)
from ....agent_sdk.session import Session
from ...common.lean_diagnostics import count_sorry
from .budget import SharedBudget
from .agents.prover import build_nexus_prover
from .agents.rater import build_nexus_rater, rate_sketches
from ...common.lean_checker import ServerPool
from .utils import ts_slug as _ts_slug

@dataclass
class PopEvolveConfig:


    population_size: int = 64
    tournament_size: int = 7

    max_total_episodes: int = 100

    max_episodes: int = 6
    turns_per_episode: int = 30
    k_workers: int = 1
    n_raters: int = 1
    n_servers: int | None = None
    p_ucb_c: float = 0.2
    top_n_ucb: int = 64
    model: str | None = None
    rater_model: str | None = None

    elo_snapshot_every: int = 1

@dataclass
class PopEvolveResult:
    solved: bool
    winning_sketch_path: Path | None
    winning_record_id: str | None
    winning_generation: int | None
    winning_worker: int | None
    generations: int
    population_path: Path
    tournament_history: list[dict] = field(default_factory=list)
    elo_history_path: Path | None = None

    @property
    def population(self) -> Population | None:
        if not self.population_path.exists():
            return None
        p = Population(self.population_path)
        return p if len(p) > 0 else None

def solve_sketch_pop_evolve(
    sketch_path: str | Path,
    *,
    project_dir: str | Path,
    pantograph_project_dir: str | Path | None = None,
    config: PopEvolveConfig | None = None,
    workdir: str | Path | None = None,
    observer: object | None = None,
) -> PopEvolveResult:

    cfg = config or PopEvolveConfig()
    src = Path(sketch_path).resolve()
    proj = Path(project_dir).resolve()
    pantograph_proj = (
        Path(pantograph_project_dir).resolve()
        if pantograph_project_dir is not None
        else proj
    )
    work_root = Path(
        workdir or proj.parent / ".miniformalizer" / "nexus" / _ts_slug("pop-evolve")
    ).resolve()
    work_root.mkdir(parents=True, exist_ok=True)

    return asyncio.run(
        _evolve(cfg, src, proj, pantograph_proj, work_root, observer)
    )

async def _evolve(
    cfg: PopEvolveConfig,
    src: Path,
    proj: Path,
    pantograph_proj: Path,
    work_root: Path,
    observer: object | None,
) -> PopEvolveResult:


    pop_path = work_root / "population.db"
    elo_history_path = work_root / "elo_history.jsonl"
    pop = Population(pop_path, pop_size=cfg.population_size)
    seed_population(pop, src)

    solved_event = asyncio.Event()
    result_holder: dict = {}
    tournament_history: list[dict] = []
    gen_counter = [0]

    episode_budget = SharedBudget(cfg.max_total_episodes)

    m = min(cfg.k_workers, 4) if cfg.n_servers is None else max(1, min(cfg.n_servers, cfg.k_workers))
    server_pool = ServerPool.for_source(pantograph_proj, src.read_text(), max_size=m)

    prover_tasks = [
        asyncio.create_task(
            _prover_loop(
                worker_id=i,
                pop=pop,
                cfg=cfg,
                src=src,
                proj=proj,
                work_root=work_root,
                observer=observer,
                solved_event=solved_event,
                result_holder=result_holder,
                gen_counter=gen_counter,
                episode_budget=episode_budget,
                server_pool=server_pool,
            ),
            name=f"prover-{i}",
        )
        for i in range(1, cfg.k_workers + 1)
    ]

    rater_tasks = [
        asyncio.create_task(
            _rater_loop(
                pop=pop,
                project_dir=proj,
                cfg=cfg,
                tournament_history=tournament_history,
                solved_event=solved_event,
                elo_history_path=elo_history_path,
                gen_counter=gen_counter,
            ),
            name=f"rater-{i}",
        )
        for i in range(1, cfg.n_raters + 1)
    ]

    try:
        await asyncio.gather(*prover_tasks)
    finally:
        solved_event.set()
        for t in prover_tasks + rater_tasks:
            if not t.done():
                t.cancel()
        await asyncio.gather(
            *prover_tasks, *rater_tasks, return_exceptions=True
        )
        try:
            await server_pool.close_all()
        except Exception:
            pass

        try:
            pop.snapshot_elo_stats(
                elo_history_path, generation=gen_counter[0], tag="final"
            )
        except Exception:
            pass
        pop.close()

    if result_holder:
        return PopEvolveResult(
            solved=True,
            winning_sketch_path=result_holder["sketch_path"],
            winning_record_id=result_holder["record_id"],
            winning_generation=result_holder["generation"],
            winning_worker=result_holder["worker"],
            generations=gen_counter[0],
            population_path=pop_path,
            tournament_history=tournament_history,
            elo_history_path=elo_history_path,
        )

    return PopEvolveResult(
        solved=False,
        winning_sketch_path=None,
        winning_record_id=None,
        winning_generation=None,
        winning_worker=None,
        generations=gen_counter[0],
        population_path=pop_path,
        tournament_history=tournament_history,
        elo_history_path=elo_history_path,
    )

async def _prover_loop(
    *,
    worker_id: int,
    pop: Population,
    cfg: PopEvolveConfig,
    src: Path,
    proj: Path,
    work_root: Path,
    observer: object | None,
    solved_event: asyncio.Event,
    result_holder: dict,
    gen_counter: list[int],
    episode_budget: SharedBudget,
    server_pool: "ServerPool",
) -> None:

    from ...common.lean_checker.pantograph_io import split_lean_header

    while not solved_event.is_set():

        if episode_budget.remaining <= 0:
            return

        parent = p_ucb_select(pop, c=cfg.p_ucb_c, top_n=cfg.top_n_ucb)
        if parent is None:
            await asyncio.sleep(0.5)
            continue

        gen_counter[0] += 1
        gen = gen_counter[0]

        inspiration_texts: list[str] = []
        for _ in range(2):
            insp = p_ucb_select(pop, c=cfg.p_ucb_c, top_n=cfg.top_n_ucb)
            if insp is not None and insp.id != parent.id:
                try:
                    inspiration_texts.append(Path(insp.sketch_path).read_text())
                except (FileNotFoundError, OSError):
                    pass

        attempt_dir = work_root / f"gen{gen:04d}_w{worker_id:02d}"
        attempt_dir.mkdir(parents=True, exist_ok=True)
        copy_path = attempt_dir / src.name
        shutil.copy2(Path(parent.sketch_path), copy_path)

        prover = build_nexus_prover(
            sketch_path=copy_path,
            project_dir=proj,
            model=cfg.model,
            max_episodes=cfg.max_episodes,
            turns_per_episode=cfg.turns_per_episode,
            inspiration_sketches=inspiration_texts,
            observer=observer,
            pool=server_pool,
        )

        session = Session()
        session.state["_nexus_budget"] = episode_budget
        async for _ev in prover.run("", session=session):
            pass

        if solved_event.is_set():
            return

        if session.state.get("_nexus_solved"):
            record = pop.add(
                copy_path, parent_id=parent.id, generation=gen, compiled=True
            )
            pop.mark_solved(record.id)
            result_holder.update(
                sketch_path=copy_path,
                record_id=record.id,
                generation=gen,
                worker=worker_id,
            )
            solved_event.set()
            return

        compiled: bool | None = None
        async with server_pool.lease() as server:
            if server is not None:
                try:
                    _, body = split_lean_header(copy_path.read_text())
                    await server.load_sorry_async(body)
                    compiled = True
                except Exception:
                    compiled = False

        pop.add(
            copy_path, parent_id=parent.id, generation=gen, compiled=compiled
        )
        pop.cull()

async def _rater_loop(
    *,
    pop: Population,
    project_dir: Path,
    cfg: PopEvolveConfig,
    tournament_history: list[dict],
    solved_event: asyncio.Event,
    elo_history_path: Path,
    gen_counter: list[int],
) -> None:

    rater_llm = build_nexus_rater(model=cfg.rater_model)
    n_tournaments = 0

    while not solved_event.is_set():
        active = pop.list_active()
        if len(active) < 2:
            await asyncio.sleep(1.0)
            continue

        k = min(cfg.tournament_size, len(active))
        pool = thompson_select(pop, k=k)
        pool_tuples = [(r.id, Path(r.sketch_path)) for r in pool]

        try:
            ranking_ids = await rate_sketches(
                pool_tuples, project_dir, llm=rater_llm
            )
        except Exception:
            await asyncio.sleep(0.5)
            continue

        if ranking_ids and len(ranking_ids) >= 2:
            elo_updates = compute_elo_from_rankings([ranking_ids], active)
            for sid, (new_elo, lambda_mean) in elo_updates.items():
                pop.update_elo(sid, new_elo, lambda_mean)
            tournament_history.append({
                "tournaments": 1,
                "updates": len(elo_updates),
            })
            n_tournaments += 1

            if cfg.elo_snapshot_every and n_tournaments % cfg.elo_snapshot_every == 0:
                try:
                    pop.snapshot_elo_stats(
                        elo_history_path,
                        generation=gen_counter[0],
                        tag=f"tournament-{n_tournaments}",
                    )
                except Exception:
                    pass

        await asyncio.sleep(0.1)
