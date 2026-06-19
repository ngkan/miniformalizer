from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from pathlib import Path
from typing import Sequence

@dataclass
class ConcurrentM2FConfig:


    project_dir: Path
    output_dir: Path
    log_dir: Path | None = None

    n_skeleton_generators: int = 3
    n_proof_writers: int = 3
    n_statement_repairers: int = 2
    n_proof_error_fixers: int = 2
    verifier_concurrency: int = 4

    max_repairs: int = 10
    max_replans: int = 21
    max_verifier_calls: int | None = None
    model: str | None = None

@dataclass
class ConcurrentM2FResult:
    project_path: Path
    run_id: str
    metrics_path: Path | None = None
    history_path: Path | None = None
    stats: dict = field(default_factory=dict)

async def run_concurrent_m2f(
    documents: Sequence[Path],
    config: ConcurrentM2FConfig,
) -> ConcurrentM2FResult:

    raise NotImplementedError
