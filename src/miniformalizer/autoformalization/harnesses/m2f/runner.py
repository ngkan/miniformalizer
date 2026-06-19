from __future__ import annotations

import asyncio
import logging
from pathlib import Path

from .loader import load_dataset
from .logging import CheckpointManager, HistoryWriter, MetricsWriter, new_run_id
from .config import M2FConfig, M2FResult
from .stage1.compiler import Stage1Result, compile_statements
from .stage2.repair import Stage2Result, repair_proofs
try:
    from ....utils.lean_project import init_lean_project, is_lean_project
except ImportError:
    def is_lean_project(path: Path) -> bool:
        return (path / "lakefile.toml").exists() or (path / "lakefile.lean").exists()

    def init_lean_project(path: Path, name: str | None = None) -> tuple[Path, str]:
        name = name or "Formalization"
        path.mkdir(parents=True, exist_ok=True)
        (path / "lakefile.toml").write_text(
            f'name = "{name}"\n', encoding="utf-8"
        )
        return path, name

log = logging.getLogger(__name__)

async def run_m2f(
    dataset_path: str | Path,
    config: M2FConfig | None = None,
) -> M2FResult:

    cfg = config or M2FConfig()
    dataset_path = Path(dataset_path)
    run_id = new_run_id()

    cfg.output_dir.mkdir(parents=True, exist_ok=True)
    assert cfg.log_dir is not None
    cfg.log_dir.mkdir(parents=True, exist_ok=True)

    metrics_path = cfg.log_dir / f"metrics_{run_id}.jsonl"
    history_path = cfg.log_dir / f"history_{run_id}.jsonl"
    metrics = MetricsWriter(metrics_path, run_id)
    history = HistoryWriter(history_path, run_id)

    stage1_ckpt = CheckpointManager(cfg.log_dir / "stage1_checkpoint.json", cfg.project_dir)
    stage2_ckpt = CheckpointManager(cfg.log_dir / "stage2_checkpoint.json", cfg.project_dir)

    metrics.run_start(pipeline="m2f")
    log.info("M2F run %s — dataset: %s", run_id, dataset_path)

    project_dir = cfg.project_dir
    if is_lean_project(project_dir):
        log.info("Using existing Lean project at %s", project_dir)
    else:
        log.info("Initializing Lean project at %s", project_dir)
        init_lean_project(project_dir, cfg.project_name)

    records = load_dataset(dataset_path)
    log.info("Loaded %d dataset records", len(records))
    metrics.log("dataset_loaded", {"path": str(dataset_path), "count": len(records)})

    if cfg.skip_stage1:
        log.info("Stage 1 skipped — using existing project at %s", project_dir)
        s1_result = Stage1Result(
            project_dir=project_dir,
            items_processed=0,
            items_compiled=0,
            repair_attempts=[],
            total_verifier_calls=0,
            total_oracle_calls=0,
        )
    else:
        s1_items = records
        if cfg.resume:
            start_idx = stage1_ckpt.read()
            if start_idx > 0:
                log.info("Resuming Stage 1 from index %d", start_idx)
                stage1_ckpt.restore()
                s1_items = [r for r in records if r.index >= start_idx]

        s1_result = await compile_statements(
            s1_items,
            project_dir=project_dir,
            base_directory=cfg.output_dir,
            config=cfg.stage1,
            on_item_done=stage1_ckpt.write,
        )
    metrics.log("stage1_done", {
        "items_processed": s1_result.items_processed,
        "items_compiled": s1_result.items_compiled,
        "scc": s1_result.scc,
        "arr": s1_result.arr,
        "verifier_calls": s1_result.total_verifier_calls,
        "oracle_calls": s1_result.total_oracle_calls,
    })

    log.info("Stage 1 complete — SCC=%.2f ARR=%.2f", s1_result.scc, s1_result.arr)

    s2_result: Stage2Result | None = None
    if cfg.stage2 is not None:

        from .loader import filter_proof_targets
        s2_items = filter_proof_targets(records)
        if cfg.resume:
            start_idx = stage2_ckpt.read()
            if start_idx > 0:
                log.info("Resuming Stage 2 from index %d", start_idx)
                stage2_ckpt.restore()
                s2_items = [r for r in s2_items if r.index >= start_idx]

        if s2_items:
            log.info("Stage 2 — %d proof targets", len(s2_items))
            s2_result = await repair_proofs(
                s2_items,
                project_dir=project_dir,
                base_directory=cfg.output_dir,
                config=cfg.stage2,
                on_item_done=stage2_ckpt.write,
            )
            metrics.log("stage2_done", {
                "items_processed": s2_result.items_processed,
                "items_repaired": s2_result.items_repaired,
                "psr": s2_result.psr,
                "average_attempts": s2_result.average_attempts,
                "verifier_calls": s2_result.total_verifier_calls,
                "oracle_calls": s2_result.total_oracle_calls,
            })

            log.info("Stage 2 complete — PSR=%.2f", s2_result.psr)
        else:
            log.info("Stage 2 skipped — no proof targets in dataset")

    totals = {
        "items_processed": s1_result.items_processed,
        "items_compiled": s1_result.items_compiled,
        "scc": s1_result.scc,
        "arr": s1_result.arr,
        "total_verifier_calls": s1_result.total_verifier_calls,
        "total_oracle_calls": s1_result.total_oracle_calls,
    }
    if s2_result is not None:
        totals.update({
            "items_repaired": s2_result.items_repaired,
            "psr": s2_result.psr,
            "stage2_verifier_calls": s2_result.total_verifier_calls,
            "stage2_oracle_calls": s2_result.total_oracle_calls,
        })
    metrics.run_end(totals=totals)

    log.info(
        "M2F run %s complete — SCC=%.2f%s",
        run_id,
        s1_result.scc,
        f" PSR={s2_result.psr:.2f}" if s2_result else "",
    )

    return M2FResult(
        stage1=s1_result,
        stage2=s2_result,
        project_path=project_dir,
        run_id=run_id,
        metrics_path=metrics_path,
        history_path=history_path,
    )
