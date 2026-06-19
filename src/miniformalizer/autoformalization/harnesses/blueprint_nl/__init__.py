from __future__ import annotations

from .graph import Node, parse_nodes, split_comment_blocks

__all__ = [
    "Node",
    "parse_nodes",
    "split_comment_blocks",
    "BlueprintNLResult",
    "run_blueprint_nl_in_dir",
    "run_blueprint_nl_in_dir_async",
    "run_blueprint_nl_on_file",
]

def __getattr__(name: str):
    if name in {
        "BlueprintNLResult",
        "run_blueprint_nl_in_dir",
        "run_blueprint_nl_in_dir_async",
        "run_blueprint_nl_on_file",
    }:
        from . import runner

        return getattr(runner, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
