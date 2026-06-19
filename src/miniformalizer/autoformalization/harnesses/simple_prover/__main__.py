from __future__ import annotations

import argparse

from .runner import run_simple_prover_on_file

def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="simple_prover", description=__doc__)
    p.add_argument(
        "--project",
        help="Lake project root (optional; auto-discovered from --target if omitted)",
    )
    p.add_argument(
        "--target",
        required=True,
        help="target .lean file (absolute, or relative to the project root)",
    )
    p.add_argument("--model", help="model alias override")
    p.add_argument(
        "--max-iterations",
        type=int,
        default=3,
        help="outer Ralph episodes (re-fires of the worker)",
    )
    p.add_argument(
        "--max-inner-iterations",
        type=int,
        default=250,
        help="per-episode assistant-turn cap",
    )
    p.add_argument("--quiet", action="store_true", help="suppress streaming output")
    return p

def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    result = run_simple_prover_on_file(
        args.target,
        project_dir=args.project,
        model=args.model,
        max_outer_iterations=args.max_iterations,
        max_inner_iterations=args.max_inner_iterations,
        verbose=not args.quiet,
    )
    print(
        f"\n{'SOLVED' if result.solved else 'UNSOLVED'}\n"
        f"  target:          {result.target_file}\n"
        f"  remaining sorry: {result.remaining_sorry}\n"
        f"  errors:          {result.n_errors}"
    )
    return 0 if result.solved else 1

if __name__ == "__main__":
    raise SystemExit(main())
