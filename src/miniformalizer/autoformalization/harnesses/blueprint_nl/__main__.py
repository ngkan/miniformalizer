from __future__ import annotations

import argparse
from pathlib import Path

from .runner import run_blueprint_nl_on_file

def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="blueprint_nl", description=__doc__)
    p.add_argument(
        "--project",
        help="Lake project root (optional; auto-discovered from --target if omitted)",
    )
    p.add_argument(
        "--target",
        required=True,
        help="target .lean module (absolute, or relative to the project root)",
    )
    p.add_argument("--main-label", help="@node label / Lean name of the target node")
    p.add_argument("--nl-proof-file", help="optional informal proof (structural guide)")
    p.add_argument("--model", help="model alias override")
    p.add_argument("--max-iterations", type=int, default=8)
    p.add_argument("--node-concurrency", type=int, default=8)
    p.add_argument("--node-retries", type=int, default=4)
    p.add_argument(
        "--skip-generation",
        action="store_true",
        help="the module already contains an NL-comment plan; go straight to proving",
    )
    return p

def main(argv: list[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    nl_proof = Path(args.nl_proof_file).read_text() if args.nl_proof_file else None
    result = run_blueprint_nl_on_file(
        args.target,
        project_dir=args.project,
        main_label=args.main_label,
        nl_proof=nl_proof,
        model=args.model,
        max_iterations=args.max_iterations,
        node_concurrency=args.node_concurrency,
        node_retries=args.node_retries,
        skip_generation=args.skip_generation,
    )
    print(
        f"\n{'SOLVED' if result.solved else 'UNSOLVED'} "
        f"after {result.iterations} iteration(s)\n"
        f"  target:   {result.target_file}\n"
        f"  proved:   {len(result.proved_labels)} nodes\n"
        f"  unproved: {result.unproved_labels}"
    )
    return 0 if result.solved else 1

if __name__ == "__main__":
    raise SystemExit(main())
