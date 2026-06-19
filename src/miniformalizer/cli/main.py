from __future__ import annotations

import argparse
import json
import sys
import time
from dataclasses import asdict
from pathlib import Path

from ..autoformalization.harnesses.minigauss import prompts
from ..utils.project import load_project, preflight
from ..tasks import Registry
from ..autoformalization.harnesses.minigauss import DEFAULT_AGENT, agent_names, spawn

def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="miniformalizer",
        description="MiniFormalizer — Lean4 autoformalization harness.",
    )
    sub = p.add_subparsers(dest="cmd", required=True)

    s = sub.add_parser("new", help="create a new Lean project by cloning the LeanProject template")
    s.add_argument("name", help="name of the new project directory")

    sub.add_parser("init", help="create .miniformalizer/project.yaml in the current directory")
    sub.add_parser("status", help="print all tasks and exit")
    sub.add_parser("agents", help="list available ADK agents")

    s = sub.add_parser(
        "formalize-project",
        help="formalize a Lake project in Lean import order",
    )
    s.add_argument("dir", nargs="?", default=".", help="Lake project directory (default: .)")
    s.add_argument(
        "--root",
        dest="roots",
        action="append",
        help="root .lean file to formalize; repeat to provide multiple roots",
    )
    s.add_argument("--model", help="model alias override")
    s.add_argument(
        "--harness",
        choices=("simple", "blueprint"),
        default="simple",
        help="per-file runner: 'simple' = transactional simple prover; "
        "'blueprint' = blueprint architect in annotate/fill-all-sorries mode "
        "(default: simple)",
    )
    s.add_argument(
        "--max-outer-iters",
        type=int,
        default=3,
        help="outer simple-prover episodes (or blueprint iterations) per file "
        "(default: 3)",
    )
    s.add_argument(
        "--node-concurrency",
        type=int,
        default=8,
        help="blueprint harness only: parallel node provers per file (default: 8)",
    )
    s.add_argument(
        "--max-inner-iters",
        type=int,
        default=250,
        help="assistant turns per simple-prover episode (default: 250)",
    )
    s.add_argument(
        "--max-file-attempts",
        type=int,
        default=3,
        help="transactional simple-prover attempts per file (default: 3)",
    )
    s.add_argument(
        "--dependency-timeout",
        type=float,
        default=30.0,
        help="seconds per Lean dependency-discovery command (default: 30)",
    )
    s.add_argument("--stop-on-error", action="store_true", help="stop after the first file error")
    s.add_argument("--quiet", action="store_true", help="suppress progress output")
    s.add_argument("--json", dest="json_out", help="write machine-readable result JSON")

    for wf in ("prove", "autoprove", "formalize"):
        s = sub.add_parser(wf, help=f"run the `{wf}` workflow on a target")
        s.add_argument("target")
        s.add_argument("--wait", action="store_true")
        s.add_argument("--agent", help="override agent (prover | planner | fixer | …)")

    s = sub.add_parser("loop_prove",
                        help="keep proving a Lean 4 file until sorry-free and compilable")
    s.add_argument("target", help="path to .lean file or theorem name")
    s.add_argument("--max-iterations", type=int, default=12,
                   help="hard cap on retry iterations (default: 12)")
    s.add_argument("--wait", action="store_true")
    s.add_argument("--agent", default="loop_prover")

    s = sub.add_parser("autoformalize")
    s.add_argument("target")
    s.add_argument("--source", required=True)
    s.add_argument("--out", default="Out.lean")
    s.add_argument("--wait", action="store_true")
    s.add_argument("--agent")

    s = sub.add_parser("latex", help="formalize all theorems/lemmas in a LaTeX file")
    s.add_argument("file", help="path to .tex source file")
    s.add_argument("--out-dir", default="Formalized",
                   help="output directory under lean_root (default: Formalized)")
    s.add_argument("--agent", default="statement_generator",
                   help="agent to use (default: statement_generator)")
    s.add_argument("--wait", action="store_true")

    s = sub.add_parser("extract", help="Stage 1: extract statements from LaTeX → manifest.json")
    s.add_argument("path", help="path to .tex file or directory of .tex files")
    s.add_argument("--out", default="manifest.json", help="output path for manifest.json")
    s.add_argument("--model", help="override model alias")
    s.add_argument("--max-reviews", type=int, default=3,
                   help="max self-review iterations (default: 3)")

    s = sub.add_parser("assemble", help="Stage 2: manifest.json → Lean 4 project (skeleton + sequential proving)")
    s.add_argument("manifest", help="path to manifest.json from stage 1")
    s.add_argument("--out", default=".", help="parent directory for the new Lake project (default: .)")
    s.add_argument("--name", help="Lean project name (default: derived from manifest title)")
    s.add_argument("--model", help="override model alias")
    s.add_argument("--skeleton-only", action="store_true",
                   help="run only Phase 2a (skeleton); skip the proof pass")
    s.add_argument("--max-build-retries", type=int, default=3,
                   help="max error_fixer retries to make Phase 2a build (default: 3)")
    s.add_argument("--prover-iterations", type=int, default=12,
                   help="max inner iterations per loop_prover dispatch (default: 12)")

    s = sub.add_parser("run", help="run a harness (ralph or nexus) inside a project directory")
    s.add_argument("dir", nargs="?", default=".", help="project directory (default: .)")
    s.add_argument("--harness", default="auto",
                   help="harness to run: ralph, nexus-episodic, nexus-pop-evolve (default: auto-detect)")
    s.add_argument("--model", help="override model alias")
    s.add_argument("--task", help="task description injected into the agent prompt (ralph only)")
    s.add_argument("--sketch", default="Sketch.lean", help="sketch filename for nexus (default: Sketch.lean)")
    s.add_argument("--n-provers", type=int, default=None,
                   help="nexus-episodic: number of parallel provers (default: 4)")
    s.add_argument("--concurrency", type=int, default=None,
                   help="nexus-episodic: max provers running at once (default: = --n-provers)")
    s.add_argument("--timeout", type=float, help="wall-clock timeout in seconds")
    s.add_argument("--max-outer-iters", type=int, default=3,
                   help="max loop iterations for ralph (default: 3)")
    s.add_argument("--max-inner-iters", type=int, default=5,
                   help="max assistant turns per iteration for ralph (default: 5)")
    s.add_argument("--max-episodes", type=int, default=None,
                   help="nexus-pop-evolve: per-generation episode cap (default: 10); not used by nexus-episodic")
    s.add_argument("--max-total-episodes", type=int, default=None,
                   help="nexus-pop-evolve: global episode budget across all workers (default: 100)")
    s.add_argument("--turns-per-episode", type=int, default=30,
                   help="turns per nexus episode (default: 30)")
    s.add_argument("--population-size", type=int, default=64,
                   help="population size for nexus-pop-evolve (default: 64)")
    s.add_argument("--tournament-size", type=int, default=7,
                   help="sketches per tournament for nexus-pop-evolve (default: 7)")
    s.add_argument("--n-raters", type=int, default=1,
                   help="concurrent rater workers for nexus-pop-evolve (default: 1)")
    s.add_argument("--p-ucb-c", type=float, default=0.2,
                   help="P-UCB exploration constant for nexus-pop-evolve (default: 0.2)")
    s.add_argument("--rater-model", default=None,
                   help="model alias for the nexus-pop-evolve rater")
    s.add_argument("--json", dest="json_out", default=None,
                   help="write machine-readable nexus result JSON to this path")
    s.add_argument("--quiet", action="store_true", help="suppress live event streaming")

    s = sub.add_parser("cancel", help="cancel a running task")
    s.add_argument("task_id")

    sub.add_parser("tui", help="launch the interactive TUI")

    s = sub.add_parser("chat", help="interactive agent chat TUI (Claude Code-style)")
    s.add_argument("--model", help="override model alias")
    s.add_argument("--agent", default="chat", help="agent name (default: chat)")

    return p

def _print_status(registry: Registry) -> None:
    tasks = registry.list()
    if not tasks:
        print("no tasks yet. run `miniformalizer prove <theorem>` or `miniformalizer tui`.")
        return
    print(f"{'ID':<7} {'WF':<14} {'STATUS':<10} {'LEAN':<10} {'ELAPSED':<9} TARGET")
    now = time.time()
    for t in tasks:
        if t.start_time is not None:
            end = t.end_time if t.end_time is not None else now
            secs = int(end - t.start_time)
            elapsed = f"{secs}s" if secs < 60 else f"{secs // 60}m{secs % 60:02d}s"
        else:
            elapsed = "-"
        print(
            f"{t.id:<7} {t.workflow:<14} {t.status:<10} "
            f"{(t.status_detail or '-'):<10} {elapsed:<9} {t.target[:50]}"
        )

def _auto_detect_harness(project_dir: Path) -> str | None:

    has_lakefile = any(
        (project_dir / n).exists() for n in ("lakefile.toml", "lakefile.lean")
    )
    has_manifest = (project_dir / "manifest.json").exists()
    has_evolve = False
    for lean_file in project_dir.glob("*.lean"):
        try:
            text = lean_file.read_text()
            if "EVOLVE-BLOCK" in text or "EVOLVE-VALUE" in text:
                has_evolve = True
                break
        except Exception:
            pass

    if has_evolve:
        return "nexus-episodic"
    if has_lakefile or has_manifest:
        return "ralph"

    if list(project_dir.iterdir()):
        return "ralph"
    return None

def _run_harness(args: argparse.Namespace) -> int:
    project_dir = Path(args.dir).resolve()
    if not project_dir.exists():
        print(f"directory not found: {project_dir}", file=sys.stderr)
        return 2

    harness = args.harness.lower()
    if harness == "auto":
        harness = _auto_detect_harness(project_dir)
        if harness is None:
            print("could not auto-detect harness. Available harnesses:", file=sys.stderr)
            print("  ralph    — generic autonomous agent with memory loop", file=sys.stderr)
            print("  nexus-episodic  — parallel provers on an EVOLVE-marked sketch", file=sys.stderr)
            print("  nexus-pop-evolve  — evolutionary search over sketch population", file=sys.stderr)
            print(f"\nHint: pass --harness explicitly, e.g.:", file=sys.stderr)
            print(f"  miniformalizer run {project_dir} --harness ralph", file=sys.stderr)
            return 2

    verbose = not getattr(args, "quiet", False)

    if harness == "ralph":
        from ..autoformalization.harnesses.ralph import run_ralph_in_dir
        try:
            result = run_ralph_in_dir(
                project_dir,
                model=args.model,
                task=args.task,
                max_inner_iterations=args.max_inner_iters,
                max_outer_iterations=args.max_outer_iters,
                verbose=verbose,
            )
        except FileNotFoundError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
        except Exception as exc:
            print(f"ralph failed: {exc}", file=sys.stderr)
            return 1
        print(f"Done. Project: {result}")
        return 0

    if harness == "nexus-sample":
        harness = "nexus-episodic"

    if harness in ("nexus-episodic", "nexus-pop-evolve"):
        from ..agent_sdk.observers import maybe_create_project_mlflow_observer
        from ..autoformalization.harnesses.nexus import solve_sketch_in_dir
        mode = "episodic" if harness == "nexus-episodic" else "pop-evolve"

        dead = None
        if args.concurrency is not None and mode != "episodic":
            dead = f"--concurrency only applies to nexus-episodic (got {harness})"
        elif args.n_provers is not None and mode == "pop-evolve":
            dead = f"--n-provers only applies to nexus-episodic (got {harness})"
        if dead is not None:
            print(f"error: {dead}", file=sys.stderr)
            return 2

        n_provers = args.n_provers if args.n_provers is not None else 4
        max_episodes = args.max_episodes if args.max_episodes is not None else 10
        max_total_episodes = (
            args.max_total_episodes if args.max_total_episodes is not None else 100
        )
        evo_kwargs = {}
        if mode == "pop-evolve":
            evo_kwargs = dict(
                population_size=args.population_size,
                tournament_size=args.tournament_size,
                n_raters=args.n_raters,
                p_ucb_c=args.p_ucb_c,
                rater_model=args.rater_model,
            )
        observer = maybe_create_project_mlflow_observer(
            project_dir,
            experiment_name="nexus",
        )
        try:
            result = solve_sketch_in_dir(
                project_dir,
                sketch_name=args.sketch,
                mode=mode,
                model=args.model,
                n_provers=n_provers,
                concurrency=args.concurrency,
                max_episodes=max_episodes,
                max_total_episodes=max_total_episodes,
                turns_per_episode=args.turns_per_episode,
                timeout=args.timeout,
                observer=observer,
                **evo_kwargs,
            )
        except FileNotFoundError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 2
        except Exception as exc:
            print(f"nexus failed: {exc}", file=sys.stderr)
            return 1
        if getattr(args, "json_out", None):
            import json as _json
            from dataclasses import asdict
            from pathlib import Path as _Path
            out = _Path(args.json_out)
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(_json.dumps(
                {k: str(v) if isinstance(v, _Path) else v
                 for k, v in vars(result).items()},
                indent=2, default=str,
            ))
            print(f"Result JSON: {out}")
        if hasattr(result, "n_solved"):
            print(
                f"{result.n_solved}/{result.n_provers} provers solved "
                f"({result.success_rate:.0%})."
            )
            if result.solved:
                print(f"Winning sketch: {result.winning_sketch_path}")
            return 0 if result.solved else 1
        if getattr(result, "solved", False):
            print(f"Solved! Winning sketch: {result.winning_sketch_path}")
            return 0
        else:
            print("Budget exhausted — no solution found.")
            return 1

    print(f"unknown harness: {harness}", file=sys.stderr)
    print("available: ralph, nexus-episodic, nexus-pop-evolve", file=sys.stderr)
    return 2

def _run_formalize_project(args: argparse.Namespace) -> int:
    from ..agent_sdk.observers import maybe_create_project_mlflow_observer
    from ..autoformalization.common import formalize_project

    project_dir = Path(args.dir).resolve()
    if not project_dir.exists():
        print(f"directory not found: {project_dir}", file=sys.stderr)
        return 2

    observer = maybe_create_project_mlflow_observer(
        project_dir,
        experiment_name="formalize_project",
    )

    if args.harness == "blueprint":
        from ..autoformalization.harnesses.blueprint_architect import (
            run_blueprint_in_dir,
        )

        runner_ = run_blueprint_in_dir
        runner_kwargs = {
            "model": args.model,
            "goal": "all",
            "max_iterations": args.max_outer_iters,
            "node_concurrency": args.node_concurrency,
            "observer": observer,
        }
    else:
        from ..autoformalization.harnesses.simple_prover import (
            run_simple_prover_transactional_in_dir,
        )

        runner_ = run_simple_prover_transactional_in_dir
        runner_kwargs = {
            "model": args.model,
            "max_outer_iterations": args.max_outer_iters,
            "max_inner_iterations": args.max_inner_iters,
            "max_attempts": args.max_file_attempts,
            "verbose": not args.quiet,
            "observer": observer,
        }

    try:
        result = formalize_project(
            project_dir,
            runner_,
            roots=args.roots,
            runner_kwargs=runner_kwargs,
            stop_on_error=args.stop_on_error,
            dependency_timeout=args.dependency_timeout,
            verbose=not args.quiet,
        )
    except (FileNotFoundError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    except Exception as exc:
        print(f"formalize-project failed: {exc}", file=sys.stderr)
        return 1

    if args.json_out:
        out = Path(args.json_out)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(json.dumps(asdict(result), indent=2, default=str), encoding="utf-8")
        print(f"Result JSON: {out}")

    print(
        "Formalize project: "
        f"solved={result.solved} ran={result.n_ran}/{result.n_files} "
        f"errors={result.n_errors} remaining_sorry={result.remaining_sorry}"
    )
    return 0 if result.solved else 1

def main() -> int:
    from ..log import setup_logging

    setup_logging()

    args = _build_parser().parse_args()

    model = getattr(args, "model", None)
    if model:
        from ..agent_sdk.config import get_config

        get_config(hydra_overrides=[f"default_alias={model}"])

    if args.cmd == "new":
        from ..utils.project import new_lean_project
        new_lean_project(Path.cwd(), args.name)
        return 0

    if args.cmd == "init":
        from ..utils.project import Project
        Project(Path.cwd(), "", Path.cwd(), None, Path.cwd(), {}, "prover", {}).init_here()
        return 0

    if args.cmd == "tui":
        from .tui import run as run_tui
        run_tui()
        return 0

    if args.cmd == "chat":
        from .chat_tui import run_chat
        run_chat(
            project_dir=Path.cwd(),
            model=getattr(args, "model", None),
            agent_name=getattr(args, "agent", "chat"),
        )
        return 0

    if args.cmd == "extract":
        from ..autoformalization.harnesses.assemble.stage1 import extract_manifest

        tex_path = Path(args.path)
        if not tex_path.exists():
            print(f"source not found: {tex_path}", file=sys.stderr)
            return 2

        try:
            extract_manifest(
                tex_path=tex_path,
                out_path=args.out,
                model=args.model,
                max_reviews=args.max_reviews,
            )
        except Exception as exc:
            print(f"extract failed: {exc}", file=sys.stderr)
            return 1
        return 0

    if args.cmd == "assemble":
        from ..autoformalization.harnesses.assemble.stage2 import run_stage2

        manifest_path = Path(args.manifest)
        if not manifest_path.exists():
            print(f"manifest not found: {manifest_path}", file=sys.stderr)
            return 2

        try:
            state = run_stage2(
                manifest_path=manifest_path,
                project_parent=Path(args.out),
                project_name=args.name,
                model=args.model,
                skip_proof_pass=args.skeleton_only,
                max_build_retries=args.max_build_retries,
                prover_max_iterations=args.prover_iterations,
            )
        except Exception as exc:
            print(f"assemble failed: {exc}", file=sys.stderr)
            return 1

        from collections import Counter
        counts = Counter(it.status for it in state.items)
        print(f"  [2] done — {dict(counts)}", file=sys.stderr)
        return 0

    if args.cmd == "run":
        return _run_harness(args)

    if args.cmd == "formalize-project":
        return _run_formalize_project(args)

    project = load_project(Path.cwd())
    registry = Registry(project.state_path)
    registry.load_if_exists()

    if args.cmd == "status":
        _print_status(registry)
        return 0

    if args.cmd == "cancel":
        ok = registry.cancel(args.task_id)
        print(f"cancelled {args.task_id}" if ok else f"nothing to cancel for {args.task_id}")
        return 0 if ok else 1

    if args.cmd == "latex":
        from ..tools.latex_utils import parse_file

        src_path = Path(args.file)
        if not src_path.exists():
            print(f"file not found: {src_path}", file=sys.stderr)
            return 2

        statements = parse_file(src_path)
        if not statements:
            print(f"no formalizable statements found in {src_path}", file=sys.stderr)
            return 1

        print(f"found {len(statements)} statement(s) in {src_path.name}")

        try:
            preflight(project)
        except RuntimeError as exc:
            print(f"preflight failed: {exc}", file=sys.stderr)
            return 2

        out_base = project.lean_root / args.out_dir
        agent_name = args.agent or project.agent or DEFAULT_AGENT
        extra = project.agent_config(agent_name)
        threads = []
        for stmt in statements:
            out_path = str(out_base / f"{stmt.identifier}.lean")
            prompt = prompts.latex_statement(
                kind=stmt.kind,
                body=stmt.plain_body,
                out_path=out_path,
                name=stmt.name or stmt.label or "",
            )
            task = registry.new("latex_formalize", stmt.identifier)
            registry.update(task.id, agent=agent_name)
            th = spawn(task, registry, prompt, agent_name=agent_name, extra=extra)
            threads.append((task.id, th))
            print(f"  spawned {task.id}: {stmt.kind} {stmt.identifier!r} → {out_path}")

        if args.wait:
            for task_id, th in threads:
                th.join()
                final = registry.get(task_id)
                status = final.status if final else "?"
                print(f"  {task_id}: {status}")
            failed = sum(
                1 for tid, _ in threads
                if (t := registry.get(tid)) and t.status != "complete"
            )
            return 0 if failed == 0 else 1

        return 0

    if args.cmd == "agents":
        for name in agent_names():
            default = " (default)" if name == (project.agent or DEFAULT_AGENT) else ""
            print(f"  {name}{default}")
        return 0

    agent_name = getattr(args, "agent", None) or project.agent

    try:
        preflight(project)
    except RuntimeError as exc:
        print(f"preflight failed: {exc}", file=sys.stderr)
        return 2

    if args.cmd == "autoformalize":
        prompt = prompts.autoformalize(args.source, args.target, args.out)
    elif args.cmd == "loop_prove":
        prompt = prompts.loop_prove(args.target)
    elif args.cmd in ("prove", "autoprove", "formalize"):
        prompt = getattr(prompts, args.cmd)(args.target)
    else:
        print(f"unknown command: {args.cmd}", file=sys.stderr)
        return 2

    task = registry.new(args.cmd, args.target)
    registry.update(task.id, agent=agent_name)
    extra = {**project.agent_config(agent_name)}
    if args.cmd == "loop_prove":
        extra["max_iterations"] = getattr(args, "max_iterations", 12)
    thread = spawn(task, registry, prompt, agent_name=agent_name, extra=extra)
    print(f"spawned {task.id} ({args.cmd} via {agent_name}: {args.target[:60]})")

    if args.wait:
        thread.join()
        final = registry.get(task.id)
        if final is not None:
            print(json.dumps(asdict(final), indent=2, default=str))
        return 0 if (final and final.status == "complete") else 1

    return 0

if __name__ == "__main__":
    sys.exit(main())
