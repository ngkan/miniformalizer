from __future__ import annotations

import json
from pathlib import Path
from typing import Any

def compute_scc(items_processed: int, items_compiled: int) -> float:

    if items_processed == 0:
        return 0.0
    return items_compiled / items_processed

def compute_arr(repair_attempts: list[int]) -> float:

    if not repair_attempts:
        return 0.0
    return sum(repair_attempts) / len(repair_attempts)

def compute_psr(items_processed: int, items_repaired: int) -> float:

    if items_processed == 0:
        return 0.0
    return items_repaired / items_processed

def compute_pb(items_processed: int, items_compiled: int) -> bool:

    return items_compiled == items_processed

def verifier_equivalent_cost(
    verifier_calls: int,
    oracle_calls: int,
    alpha: float = 0.10,
) -> float:

    return verifier_calls + alpha * oracle_calls

def compute_from_metrics_log(path: str | Path) -> dict[str, Any]:

    p = Path(path)
    if not p.exists():
        raise FileNotFoundError(f"Metrics log not found: {path}")

    items_processed = 0
    items_compiled = 0
    items_repaired = 0
    verifier_calls = 0
    oracle_calls = 0
    repair_attempts: list[int] = []
    run_id = ""
    pipeline = ""

    with open(p, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue

            run_id = rec.get("run_id", run_id)
            event = rec.get("event", "")
            data = rec.get("data", {})

            if event == "run_start":
                pipeline = data.get("pipeline", pipeline)

            elif event == "stage1_done":
                items_processed = data.get("items_processed", items_processed)
                items_compiled = data.get("items_compiled", items_compiled)
                verifier_calls = data.get("verifier_calls", verifier_calls)
                oracle_calls = data.get("oracle_calls", oracle_calls)
                arr_val = data.get("arr")
                if arr_val is not None:

                    pass

            elif event == "stage2_done":
                items_repaired = data.get("items_repaired", items_repaired)
                verifier_calls += data.get("verifier_calls", 0)
                oracle_calls += data.get("oracle_calls", 0)

            elif event == "run_end":
                if "total_verifier_calls" in data:
                    verifier_calls = data["total_verifier_calls"]
                if "total_oracle_calls" in data:
                    oracle_calls = data["total_oracle_calls"]

    return {
        "run_id": run_id,
        "pipeline": pipeline,
        "items_processed": items_processed,
        "items_compiled": items_compiled,
        "items_repaired": items_repaired,
        "total_verifier_calls": verifier_calls,
        "total_oracle_calls": oracle_calls,
        "scc": compute_scc(items_processed, items_compiled),
        "arr": compute_arr(repair_attempts),
        "psr": compute_psr(items_processed, items_repaired),
        "pb": compute_pb(items_processed, items_compiled),
        "vec": verifier_equivalent_cost(verifier_calls, oracle_calls),
        "repair_attempts": repair_attempts,
    }
