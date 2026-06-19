from __future__ import annotations

import json
from pathlib import Path

from ....schema.dataset_record import DatasetRecord

def load_dataset(path: str | Path) -> list[DatasetRecord]:

    raw = Path(path).read_text(encoding="utf-8")
    data = json.loads(raw)

    if not isinstance(data, list):
        raise ValueError(f"Dataset must be a JSON array, got {type(data).__name__}")

    records: list[DatasetRecord] = []
    seen: set[int] = set()
    for i, obj in enumerate(data):
        if not isinstance(obj, dict):
            raise ValueError(f"Dataset[{i}] is not a JSON object, got {type(obj).__name__}")
        try:
            rec = DatasetRecord.from_dict(obj)
        except Exception as exc:
            raise ValueError(f"Dataset[{i}]: failed to parse record: {exc}") from exc
        if rec.index in seen:
            raise ValueError(f"Duplicate index {rec.index} at position {i}")
        seen.add(rec.index)
        records.append(rec)

    records.sort(key=lambda r: r.index)
    return records

def filter_proof_targets(records: list[DatasetRecord]) -> list[DatasetRecord]:

    return [r for r in records if r.is_proof_target()]
