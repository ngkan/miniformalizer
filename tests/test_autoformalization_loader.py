from __future__ import annotations

import json
import tempfile
from pathlib import Path

import pytest

from miniformalizer.autoformalization.harnesses.m2f.loader import load_dataset, filter_proof_targets
from miniformalizer.schema import DatasetRecord

def _write_dataset(path: Path, records: list[dict]) -> None:
    path.write_text(json.dumps(records))

def test_load_empty_dataset():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "empty.json"
        _write_dataset(p, [])
        records = load_dataset(p)
        assert records == []

def test_load_single_record():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "single.json"
        _write_dataset(
            p,
            [
                {
                    "index": 0,
                    "label": "Lemma 1.1",
                    "env": "lemma",
                    "content": "If $x > 0$ then $x^2 > 0$.",
                    "proof": "Trivial by ordered field axioms.",
                }
            ],
        )
        records = load_dataset(p)
        assert len(records) == 1
        r = records[0]
        assert r.index == 0
        assert r.label == "Lemma 1.1"
        assert r.env == "lemma"
        assert r.content == "If $x > 0$ then $x^2 > 0$."
        assert r.proof == "Trivial by ordered field axioms."

def test_load_sorts_by_index():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "unsorted.json"
        _write_dataset(
            p,
            [
                {"index": 5, "label": "Def 1.5", "env": "def"},
                {"index": 1, "label": "Lemma 1.1", "env": "lemma"},
                {"index": 3, "label": "Thm 1.3", "env": "theorem"},
            ],
        )
        records = load_dataset(p)
        indices = [r.index for r in records]
        assert indices == [1, 3, 5]

def test_duplicate_index_raises():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "dup.json"
        _write_dataset(
            p,
            [
                {"index": 1, "label": "Lemma 1.1", "env": "lemma"},
                {"index": 1, "label": "Lemma 1.1 (dup)", "env": "lemma"},
            ],
        )
        with pytest.raises(ValueError, match="Duplicate index"):
            load_dataset(p)

def test_non_array_raises():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "obj.json"
        p.write_text('{"index": 0, "label": "x"}')
        with pytest.raises(ValueError, match="JSON array"):
            load_dataset(p)

def test_non_dict_element_raises():
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "bad.json"
        p.write_text('[1, 2, 3]')
        with pytest.raises(ValueError, match="not a JSON object"):
            load_dataset(p)

def test_filter_proof_targets():
    records = [
        DatasetRecord(index=0, label="Def 1.1", env="def", content="A set...", proof=""),
        DatasetRecord(
            index=1,
            label="Lemma 1.2",
            env="lemma",
            content="$P \\implies Q$",
            proof="Assume P, then...",
        ),
        DatasetRecord(
            index=2,
            label="Thm 1.3",
            env="theorem",
            content="$R$",
            proof="By Lemma 1.2...",
        ),
    ]
    targets = filter_proof_targets(records)
    assert len(targets) == 2
    assert targets[0].label == "Lemma 1.2"
    assert targets[1].label == "Thm 1.3"

def test_filter_proof_targets_empty_proof_excluded():
    records = [
        DatasetRecord(
            index=0,
            label="Theorem 1.0",
            env="theorem",
            content="Something profound",
            proof="   \n  ",
        ),
    ]
    assert filter_proof_targets(records) == []

def test_file_not_found():
    with pytest.raises(FileNotFoundError):
        load_dataset("/nonexistent/path.json")
