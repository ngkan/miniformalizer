from __future__ import annotations

__all__ = [
    "load_dataset",
    "filter_proof_targets",
    "compile_statements",
    "Stage1Config",
    "Stage1Result",
    "run_stage1",
    "run_stage1_async",
    "Stage1PipelineResult",
    "extract_manifest",
    "extract_manifest_async",
    "repair_proofs",
    "Stage2Config",
    "Stage2Result",
    "run_m2f",
    "M2FConfig",
    "M2FResult",
    "MetricsWriter",
    "HistoryWriter",
    "CheckpointManager",
    "ModelCallLogger",
    "new_run_id",
    "compute_scc",
    "compute_arr",
    "compute_psr",
    "compute_pb",
    "verifier_equivalent_cost",
    "compute_from_metrics_log",
]

def __getattr__(name: str):
    if name in ("load_dataset", "filter_proof_targets"):
        from .harnesses.m2f.loader import load_dataset, filter_proof_targets
        return {"load_dataset": load_dataset, "filter_proof_targets": filter_proof_targets}[
            name
        ]
    if name in (
        "run_stage1", "run_stage1_async", "Stage1PipelineResult",
        "extract_manifest", "extract_manifest_async",
    ):
        from .harnesses.assemble.stage1 import (
            run_stage1, run_stage1_async, Stage1PipelineResult,
            extract_manifest, extract_manifest_async,
        )
        return {
            "run_stage1": run_stage1,
            "run_stage1_async": run_stage1_async,
            "Stage1PipelineResult": Stage1PipelineResult,
            "extract_manifest": extract_manifest,
            "extract_manifest_async": extract_manifest_async,
        }[name]
    if name in ("compile_statements", "Stage1Config", "Stage1Result"):
        from .harnesses.m2f.stage1 import compile_statements, Stage1Config, Stage1Result
        return {
            "compile_statements": compile_statements,
            "Stage1Config": Stage1Config,
            "Stage1Result": Stage1Result,
        }[name]
    if name in ("repair_proofs", "Stage2Config", "Stage2Result"):
        from .harnesses.m2f.stage2 import repair_proofs, Stage2Config, Stage2Result
        return {
            "repair_proofs": repair_proofs,
            "Stage2Config": Stage2Config,
            "Stage2Result": Stage2Result,
        }[name]
    if name in ("MetricsWriter", "HistoryWriter", "CheckpointManager",
                "ModelCallLogger", "new_run_id"):
        from .harnesses.m2f.logging import (
            MetricsWriter, HistoryWriter, CheckpointManager,
            ModelCallLogger, new_run_id,
        )
        return {
            "MetricsWriter": MetricsWriter,
            "HistoryWriter": HistoryWriter,
            "CheckpointManager": CheckpointManager,
            "ModelCallLogger": ModelCallLogger,
            "new_run_id": new_run_id,
        }[name]
    if name in ("run_m2f", "M2FConfig", "M2FResult"):
        from .harnesses.m2f import run_m2f, M2FConfig, M2FResult
        return {
            "run_m2f": run_m2f,
            "M2FConfig": M2FConfig,
            "M2FResult": M2FResult,
        }[name]
    if name in ("compute_scc", "compute_arr", "compute_psr", "compute_pb",
                "verifier_equivalent_cost", "compute_from_metrics_log"):
        from .eval import (
            compute_scc, compute_arr, compute_psr, compute_pb,
            verifier_equivalent_cost, compute_from_metrics_log,
        )
        return {
            "compute_scc": compute_scc,
            "compute_arr": compute_arr,
            "compute_psr": compute_psr,
            "compute_pb": compute_pb,
            "verifier_equivalent_cost": verifier_equivalent_cost,
            "compute_from_metrics_log": compute_from_metrics_log,
        }[name]
    raise AttributeError(f"module 'miniformalizer.autoformalization' has no attribute {name!r}")
