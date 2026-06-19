from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

from rich.console import Console
from rich.table import Table

from miniformalizer.agent_sdk.observers import maybe_create_project_mlflow_observer
from miniformalizer.autoformalization.harnesses.nexus import (
    PopEvolveConfig,
    PopEvolveResult,
    SampleResult,
    solve_sketch_sample,
    solve_sketch_pop_evolve,
)
from miniformalizer.autoformalization.harnesses.nexus.markers import (
    MarkerError,
    parse_regions,
)

console = Console(highlight=False)

def _validate_sketch(path: Path) -> None:
    if not path.exists():
        console.print(f"[red]Sketch not found:[/red] {path}")
        sys.exit(2)
    if not path.is_file():
        console.print(f"[red]Not a file:[/red] {path}")
        sys.exit(2)
    try:
        regions = parse_regions(path.read_text())
    except MarkerError as exc:
        console.print(f"[red]Invalid sketch:[/red] {exc}")
        sys.exit(2)
    console.print(
        f"[dim]Sketch has {len(regions)} editable region(s) "
        f"({sum(1 for r in regions if r.kind == 'block')} block, "
        f"{sum(1 for r in regions if r.kind == 'value')} value).[/dim]"
    )

def _validate_project(path: Path) -> None:
    if not path.exists() or not path.is_dir():
        console.print(f"[red]Project dir not found or not a directory:[/red] {path}")
        sys.exit(2)
    lakefile = next(
        (path / name for name in ("lakefile.toml", "lakefile.lean") if (path / name).exists()),
        None,
    )
    if lakefile is None:
        console.print(
            f"[yellow]Warning:[/yellow] {path} has no lakefile.{{toml,lean}} — "
            "Lean verification may fail."
        )

def _config_table(args: argparse.Namespace) -> Table:
    t = Table(show_header=False, box=None, pad_edge=False)
    t.add_column("k", style="dim", min_width=22)
    t.add_column("v")
    t.add_row("sketch", str(args.sketch))
    t.add_row("project-dir", str(args.project_dir))
    t.add_row("mode", args.mode)
    t.add_row("model", args.model or "(from configs/)")
    t.add_row("workdir", str(args.workdir) if args.workdir else "(auto)")
    t.add_row("timeout", f"{args.timeout}s" if args.timeout else "(none)")
    n_provers = args.n_provers if args.n_provers is not None else 4
    max_episodes = args.max_episodes if args.max_episodes is not None else 10
    max_total_episodes = (
        args.max_total_episodes if args.max_total_episodes is not None else 100
    )
    if args.mode == "pop-evolve":
        t.add_row("max-total-episodes", str(max_total_episodes))
        t.add_row("max-episodes", str(max_episodes))
    t.add_row("turns-per-episode", str(args.turns_per_episode))
    if args.mode == "episodic":
        t.add_row("n-provers", str(n_provers))
        t.add_row("concurrency", str(args.concurrency if args.concurrency is not None else n_provers))
        t.add_row("n-lean-servers", str(args.n_lean_servers) if args.n_lean_servers is not None else "(auto)")
    else:
        t.add_row("population-size", str(args.population_size))
        t.add_row("tournament-size", str(args.tournament_size))
        t.add_row("n-raters", str(args.n_raters))
        t.add_row("p-ucb-c", str(args.p_ucb_c))
        t.add_row("rater-model", args.rater_model or "(from configs/)")
    return t

def _print_result_sample(result: SampleResult, elapsed: float) -> None:
    status = "[green]SOLVED[/green]" if result.solved else "[red]NOT SOLVED[/red]"
    console.rule(status)
    console.print(f"elapsed: {elapsed:.1f}s")
    console.print(
        f"solved: {result.n_solved}/{result.n_provers} provers "
        f"({result.success_rate:.0%})"
    )
    if result.solved:
        console.print(f"solved attempts: {result.solved_attempts}")
        console.print(f"winning attempt: #{result.winning_attempt}")
        console.print(f"winning sketch:  {result.winning_sketch_path}")
    if getattr(result, "archive_path", None) is not None:
        console.print(f"sketch archive:  {result.archive_path}")
    t = Table(show_header=True, box=None, pad_edge=False)
    t.add_column("attempt", justify="right")
    t.add_column("solved")
    t.add_column("episodes", justify="right")
    t.add_column("copy")
    t.add_column("error")
    for a in result.attempts:
        t.add_row(
            str(a.attempt),
            "[green]y[/green]" if a.solved else "[dim]n[/dim]",
            str(a.episodes_used) if a.episodes_used is not None else "-",
            str(a.sketch_copy.name),
            a.error or "",
        )
    console.print(t)

def _print_result_pop_evolve(result: PopEvolveResult, elapsed: float) -> None:
    status = "[green]SOLVED[/green]" if result.solved else "[red]NOT SOLVED[/red]"
    console.rule(status)
    console.print(f"elapsed:        {elapsed:.1f}s")
    console.print(f"generations:    {result.generations}")
    console.print(f"population file: {result.population_path}")
    if result.elo_history_path is not None:
        console.print(f"elo history:    {result.elo_history_path}")
    if result.solved:
        console.print(f"winning record:  {result.winning_record_id}")
        console.print(f"winning sketch:  {result.winning_sketch_path}")
    if result.tournament_history:
        console.print(
            f"tournaments:     "
            f"{sum(h['tournaments'] for h in result.tournament_history)} runs, "
            f"{sum(h['updates'] for h in result.tournament_history)} elo updates"
        )

def _result_to_dict(result: SampleResult | PopEvolveResult) -> dict:
    if isinstance(result, SampleResult):
        return {
            "mode": "episodic",
            "solved": result.solved,
            "n_provers": result.n_provers,
            "n_solved": result.n_solved,
            "success_rate": result.success_rate,
            "solved_attempts": result.solved_attempts,
            "total_episodes": result.total_episodes,
            "winning_attempt": result.winning_attempt,
            "winning_sketch_path": str(result.winning_sketch_path)
            if result.winning_sketch_path
            else None,
            "archive_path": str(result.archive_path)
            if getattr(result, "archive_path", None)
            else None,
            "attempts": [
                {
                    "attempt": a.attempt,
                    "task_id": a.task_id,
                    "solved": a.solved,
                    "episodes_used": a.episodes_used,
                    "sketch_copy": str(a.sketch_copy),
                    "error": a.error,
                }
                for a in result.attempts
            ],
        }
    return {
        "mode": "pop-evolve",
        "solved": result.solved,
        "generations": result.generations,
        "winning_record_id": result.winning_record_id,
        "winning_sketch_path": str(result.winning_sketch_path)
        if result.winning_sketch_path
        else None,
        "population_path": str(result.population_path),
        "elo_history_path": str(result.elo_history_path)
        if result.elo_history_path
        else None,
        "tournament_history": result.tournament_history,
    }

def _run(args: argparse.Namespace) -> SampleResult | PopEvolveResult:
    n_provers = args.n_provers if args.n_provers is not None else 4
    max_episodes = args.max_episodes if args.max_episodes is not None else 10
    max_total_episodes = (
        args.max_total_episodes if args.max_total_episodes is not None else 100
    )
    observer = maybe_create_project_mlflow_observer(
        args.project_dir,
        experiment_name="nexus",
    )
    if args.mode == "episodic":
        return solve_sketch_sample(
            sketch_path=args.sketch,
            project_dir=args.project_dir,
            workdir=args.workdir,
            n_provers=n_provers,
            concurrency=args.concurrency,
            n_lean_servers=args.n_lean_servers,
            turns_per_episode=args.turns_per_episode,
            model=args.model,
            timeout=args.timeout,
            observer=observer,
        )
    cfg = PopEvolveConfig(
        population_size=args.population_size,
        max_total_episodes=max_total_episodes,
        tournament_size=args.tournament_size,
        n_raters=args.n_raters,
        p_ucb_c=args.p_ucb_c,
        max_episodes=max_episodes,
        turns_per_episode=args.turns_per_episode,
        model=args.model,
        rater_model=args.rater_model,
    )
    return solve_sketch_pop_evolve(
        sketch_path=args.sketch,
        project_dir=args.project_dir,
        config=cfg,
        workdir=args.workdir,
        observer=observer,
    )

def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="python -m miniformalizer.autoformalization.harnesses.nexus",
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("sketch", type=Path, help="Path to the sketch .lean file")
    p.add_argument(
        "--project-dir",
        type=Path,
        required=True,
        help="Lake project root that contains the sketch",
    )
    p.add_argument(
        "--mode",
        choices=("episodic", "sample", "pop-evolve"),
        default="episodic",
        help="Search mode: episodic (N independent provers, pass@N) or pop-evolve (evolutionary population). Default: episodic. 'sample' is a deprecated alias.",
    )
    p.add_argument("--model", default=None, help="Prover model alias (overrides configs/)")
    p.add_argument(
        "--workdir",
        type=Path,
        default=None,
        help="Output directory for attempt copies and population.db (default: auto)",
    )
    p.add_argument("--timeout", type=float, default=None, help="Wall-clock timeout in seconds")
    p.add_argument(
        "--json",
        dest="json_out",
        type=Path,
        default=None,
        help="Write machine-readable result JSON to this path",
    )

    s_grp = p.add_argument_group("episodic mode")
    s_grp.add_argument(
        "--n-provers",
        type=int,
        default=None,
        help="Number of independent provers (pass@N, default: 4)",
    )
    s_grp.add_argument(
        "--concurrency",
        type=int,
        default=None,
        help="Max provers running at once (default: = --n-provers)",
    )
    s_grp.add_argument(
        "--n-lean-servers",
        type=int,
        default=None,
        help="Max Pantograph Lean server subprocesses in the shared pool (default: min(concurrency, 4))",
    )

    p.add_argument(
        "--max-total-episodes",
        type=int,
        default=None,
        help="pop-evolve only: global episode budget across all workers (default: 100)",
    )
    p.add_argument(
        "--max-episodes",
        type=int,
        default=None,
        help="pop-evolve only: per-generation Ralph cap (default: 10). Not used by episodic.",
    )

    e_grp = p.add_argument_group("pop-evolve mode")
    e_grp.add_argument("--population-size", type=int, default=64)
    e_grp.add_argument("--turns-per-episode", type=int, default=30)
    e_grp.add_argument("--tournament-size", type=int, default=7, help="Sketches per tournament (P in the paper)")
    e_grp.add_argument("--n-raters", type=int, default=1, help="Concurrent rater workers")
    e_grp.add_argument("--p-ucb-c", type=float, default=0.2, help="P-UCB exploration constant")
    e_grp.add_argument("--rater-model", default=None, help="Model alias for the rater")
    return p

def _normalize_mode(mode: str) -> str:

    return "episodic" if mode == "sample" else mode

def _validate_mode_flags(args: argparse.Namespace, parser: argparse.ArgumentParser) -> None:

    args.mode = _normalize_mode(args.mode)
    m = args.mode
    if args.concurrency is not None and m != "episodic":
        parser.error(f"--concurrency only applies to episodic mode (got {m!r})")
    if args.n_lean_servers is not None and m != "episodic":
        parser.error(f"--n-lean-servers only applies to episodic mode (got {m!r})")
    if args.n_provers is not None and m != "episodic":
        parser.error(f"--n-provers only applies to episodic mode (got {m!r})")
    if args.max_episodes is not None and m == "episodic":
        parser.error("--max-episodes has no effect in episodic mode (one episode per prover)")
    if args.max_total_episodes is not None and m == "episodic":
        parser.error("--max-total-episodes only applies to pop-evolve mode")

def main() -> None:
    from miniformalizer.log import setup_logging

    setup_logging()

    parser = build_parser()
    args = parser.parse_args()
    _validate_mode_flags(args, parser)
    args.sketch = args.sketch.resolve()
    args.project_dir = args.project_dir.resolve()

    _validate_sketch(args.sketch)
    _validate_project(args.project_dir)

    console.rule(f"Nexus / {args.mode}")
    console.print(_config_table(args))
    console.print()

    started = time.monotonic()
    try:
        result = _run(args)
    except KeyboardInterrupt:
        console.print("\n[yellow]Interrupted by user.[/yellow]")
        sys.exit(130)
    elapsed = time.monotonic() - started

    if isinstance(result, SampleResult):
        _print_result_sample(result, elapsed)
    else:
        _print_result_pop_evolve(result, elapsed)

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(_result_to_dict(result), indent=2))
        console.print(f"[dim]Result JSON: {args.json_out}[/dim]")

    sys.exit(0 if result.solved else 1)

if __name__ == "__main__":
    main()
