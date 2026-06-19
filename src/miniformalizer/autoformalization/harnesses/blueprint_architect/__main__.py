from __future__ import annotations

import argparse
import asyncio
from pathlib import Path

from .runner import run_architect, run_blueprint_in_dir

def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="blueprint_architect", description=__doc__)
    p.add_argument(
        "--project",
        help="Lake project root (optional; auto-discovered from --module if omitted)",
    )
    p.add_argument("--module", required=True, help="target .lean module file")
    p.add_argument("--statement", default="", help="formal target theorem (inline)")
    p.add_argument("--statement-file", help="file holding the formal target theorem")
    p.add_argument("--nl-proof-file", help="optional informal proof (structural guide)")
    p.add_argument("--main-label", help="blueprint label of the target node")
    p.add_argument("--model", help="model alias override")
    p.add_argument("--max-iterations", type=int, default=4)
    p.add_argument("--node-concurrency", type=int, default=8)
    p.add_argument("--node-retries", type=int, default=6)
    p.add_argument(
        "--pool-size",
        type=int,
        default=None,
        help="max warm Pantograph subprocesses (each preloads Mathlib). "
        "Separate from --node-concurrency: a server is leased only for the brief "
        "Lean check inside a long LLM turn, so the pool needs far fewer servers "
        "than provers. Default: 1.",
    )
    p.add_argument(
        "--goal",
        choices=("main", "all"),
        default=None,
        help="success criterion: 'main' = the --main-label node is proved; "
        "'all' = the whole module is sorry-free. Default is auto: 'main' when "
        "--main-label is given, otherwise 'all' (never the fragile last node).",
    )
    p.add_argument(
        "--skip-generation",
        action="store_true",
        help="the module already contains the blueprint; go straight to proving",
    )
    p.add_argument(
        "--no-guidance",
        dest="use_guidance",
        action="store_false",
        help="do NOT inline the project's local `informal_guidance/` material "
        "into the generator prompt (the 'without guide' A/B arm)",
    )
    return p

def _resolve_project_and_module(
    project_arg: str | None,
    module_arg: str,
) -> tuple[Path, Path]:

    from ...common.lean_diagnostics import find_lake_root

    raw_module = Path(module_arg).expanduser()
    cwd_module = raw_module if raw_module.is_absolute() else Path.cwd() / raw_module
    cwd_module = cwd_module.resolve()

    if project_arg:
        project = Path(project_arg).expanduser().resolve()
        if raw_module.is_absolute():
            module = raw_module.resolve()
        elif cwd_module.exists():
            module = cwd_module
        else:
            module = (project / raw_module).resolve()
        return project, module

    module = cwd_module
    return find_lake_root(module), module

def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    statement = args.statement
    if args.statement_file:
        statement = Path(args.statement_file).read_text()
    nl_proof = Path(args.nl_proof_file).read_text() if args.nl_proof_file else None

    project, module = _resolve_project_and_module(args.project, args.module)

    goal = args.goal or ("main" if args.main_label else "all")

    if statement and not args.skip_generation:

        result = asyncio.run(
            run_architect(
                statement,
                project_dir=project,
                module_file=module,
                nl_proof=nl_proof,
                main_label=args.main_label,
                max_iterations=args.max_iterations,
                node_concurrency=args.node_concurrency,
                node_retries=args.node_retries,
                pool_size=args.pool_size,
                model=args.model,
                skip_generation=False,
                goal=goal,
                use_guidance=args.use_guidance,
            )
        )
    elif args.skip_generation:

        result = asyncio.run(
            run_architect(
                "",
                project_dir=project,
                module_file=module,
                nl_proof=nl_proof,
                main_label=args.main_label,
                max_iterations=args.max_iterations,
                node_concurrency=args.node_concurrency,
                node_retries=args.node_retries,
                pool_size=args.pool_size,
                model=args.model,
                skip_generation=True,
                goal=goal,
                use_guidance=args.use_guidance,
            )
        )
    else:

        if not module.exists():
            raise SystemExit(
                "--statement/--statement-file is required when the module "
                "file does not exist yet"
            )
        result = asyncio.run(
            run_blueprint_in_dir(
                project,
                target_file=module,
                nl_proof=nl_proof,
                main_label=args.main_label,
                max_iterations=args.max_iterations,
                node_concurrency=args.node_concurrency,
                node_retries=args.node_retries,
                pool_size=args.pool_size,
                model=args.model,
                goal=goal,
                use_guidance=args.use_guidance,
            )
        )
    flagged = (
        f"  FLAGGED (statement_wrong on your spec): {result.flagged_specs}\n"
        if result.flagged_specs
        else ""
    )
    print(
        f"\n{'SOLVED' if result.solved else 'UNSOLVED'} "
        f"after {result.iterations} iteration(s)\n"
        f"  proved:   {len(result.proved_labels)} nodes\n"
        f"  unproved: {result.unproved_labels}\n"
        f"{flagged}"
        f"  project:  {result.project_dir}"
    )
    return 0 if result.solved else 1

if __name__ == "__main__":
    raise SystemExit(main())
