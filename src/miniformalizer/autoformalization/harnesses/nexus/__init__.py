from __future__ import annotations

from pathlib import Path

from ....agent_sdk.observers import maybe_create_project_mlflow_observer
from .agents.prover import ProverSubagent, build_nexus_prover
from .agents.rater import build_nexus_rater
from .markers import MarkerError, Region, parse_regions
from .population import Population, SketchRecord, compute_elo_from_rankings, p_ucb_select, thompson_select
from .runner_sample import AttemptOutcome, SampleResult, solve_sketch_sample
from .runner_pop_evolve import PopEvolveConfig, PopEvolveResult, solve_sketch_pop_evolve
from .sketch_tools import SketchConventionError

__all__ = [
    "AttemptOutcome",
    "PopEvolveConfig",
    "PopEvolveResult",
    "MarkerError",
    "SampleResult",
    "Population",
    "ProverSubagent",
    "Region",
    "SketchConventionError",
    "SketchRecord",
    "build_nexus_prover",
    "build_nexus_rater",
    "compute_elo_from_rankings",
    "p_ucb_select",
    "parse_regions",
    "solve_sketch_sample",
    "solve_sketch_pop_evolve",
    "solve_sketch_in_dir",
    "thompson_select",
]

def solve_sketch_in_dir(
    project_dir: str | Path,
    *,
    sketch_name: str = "Sketch.lean",
    mode: str = "episodic",
    model: str | None = None,
    n_provers: int = 4,
    concurrency: int | None = None,
    max_episodes: int = 10,
    max_total_episodes: int = 100,
    turns_per_episode: int = 30,
    timeout: float | None = None,
    pantograph_project_dir: str | Path | None = None,
    observer: object | None = None,
    **kwargs,
) -> SampleResult | PopEvolveResult:

    project_dir = Path(project_dir).resolve()
    if not project_dir.exists():
        raise FileNotFoundError(f"project directory not found: {project_dir}")
    lakefile = next(
        (project_dir / n for n in ("lakefile.toml", "lakefile.lean") if (project_dir / n).exists()),
        None,
    )
    if lakefile is None:
        raise FileNotFoundError(f"not a Lake project (no lakefile): {project_dir}")

    if observer is None:
        observer = maybe_create_project_mlflow_observer(
            project_dir,
            experiment_name="nexus",
        )

    sketch_path = project_dir / sketch_name
    if not sketch_path.exists():

        candidates = list(project_dir.glob("*.lean"))
        evolve_candidates = []
        for c in candidates:
            try:
                text = c.read_text()
                if "EVOLVE-BLOCK" in text or "EVOLVE-VALUE" in text:
                    evolve_candidates.append(c)
            except Exception:
                pass
        if len(evolve_candidates) == 0:
            raise FileNotFoundError(
                f"sketch not found: {sketch_path} (and no .lean file with EVOLVE markers in {project_dir})"
            )
        if len(evolve_candidates) == 1:
            sketch_path = evolve_candidates[0]
        else:
            names = ", ".join(c.name for c in evolve_candidates)
            raise FileNotFoundError(
                f"multiple EVOLVE-marked sketches found ({names}); "
                f"pass --sketch to pick one"
            )

    mode = mode.lower()
    if mode == "sample":
        mode = "episodic"
    if mode == "episodic":
        return solve_sketch_sample(
            sketch_path,
            project_dir=project_dir,
            n_provers=n_provers,
            concurrency=concurrency,
            turns_per_episode=turns_per_episode,
            model=model,
            timeout=timeout,
            pantograph_project_dir=pantograph_project_dir,
            observer=observer,
        )
    elif mode == "pop-evolve":
        config = kwargs.pop("config", None)
        if config is None:
            from .runner_pop_evolve import PopEvolveConfig
            config = PopEvolveConfig(
                model=model,
                max_episodes=max_episodes,
                max_total_episodes=max_total_episodes,
                turns_per_episode=turns_per_episode,
                **kwargs,
            )
        return solve_sketch_pop_evolve(
            sketch_path,
            project_dir=project_dir,
            pantograph_project_dir=pantograph_project_dir,
            config=config,
            observer=observer,
        )
    else:
        raise ValueError(f"unknown mode: {mode!r} (expected 'episodic' or 'pop-evolve')")
