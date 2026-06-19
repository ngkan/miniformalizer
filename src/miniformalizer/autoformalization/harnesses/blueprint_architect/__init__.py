from __future__ import annotations

from .blueprint import Blueprint, Diagnosis, Node, NodeStatus, SourceSpan, locate_in_source

__all__ = [
    "Blueprint",
    "Node",
    "NodeStatus",
    "Diagnosis",
    "SourceSpan",
    "locate_in_source",
    "ArchitectResult",
    "run_architect",
    "run_blueprint_in_dir",
    "run_blueprint_on_file",
]

def __getattr__(name: str):
    if name in {
        "run_architect",
        "run_blueprint_in_dir",
        "run_blueprint_on_file",
        "ArchitectResult",
    }:
        from . import runner

        return getattr(runner, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
