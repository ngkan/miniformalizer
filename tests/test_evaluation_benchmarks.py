from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from evaluation.benchmarks import FileBenchmark
from evaluation.registry import build_method, build_task, list_tasks

def test_file_benchmark_loads_jsonl_and_filters_split(tmp_path: Path) -> None:
    path = tmp_path / "minif2f.jsonl"
    rows = [
        {
            "id": "algebra/amgm",
            "split": "test",
            "header": "import Mathlib",
            "formal_statement": "theorem amgm : True := by trivial",
            "nl_statement": "AM-GM toy problem.",
            "nl_proof": "Trivial in this fixture.",
        },
        {
            "id": "train_problem",
            "split": "train",
            "formal_statement": "theorem train_problem : True := by trivial",
        },
    ]
    path.write_text("\n".join(json.dumps(row) for row in rows), encoding="utf-8")

    instances = list(FileBenchmark("minif2f", path, split="test").instances())

    assert [inst.id for inst in instances] == ["algebra_amgm"]
    payload = instances[0].payload
    assert payload["benchmark"] == "minif2f"
    assert payload["source_id"] == "algebra/amgm"
    assert payload["split"] == "test"
    assert payload["header"] == "import Mathlib"
    assert payload["formal_statement"].startswith("theorem amgm")
    assert payload["informal_statement"] == "AM-GM toy problem."
    assert payload["informal_proof"] == "Trivial in this fixture."

def test_file_benchmark_dedupes_safe_ids(tmp_path: Path) -> None:
    path = tmp_path / "putnam.json"
    path.write_text(
        json.dumps(
            [
                {"problem_name": "2020/A1", "formal_statement": "theorem a : True := by trivial"},
                {"problem_name": "2020 A1", "formal_statement": "theorem b : True := by trivial"},
            ]
        ),
        encoding="utf-8",
    )

    instances = list(FileBenchmark("putnam", path).instances())

    assert [inst.id for inst in instances] == ["2020_A1", "2020_A1_2"]
    assert [inst.payload["source_id"] for inst in instances] == ["2020/A1", "2020 A1"]

def test_file_benchmark_loads_json_list_field(tmp_path: Path) -> None:
    path = tmp_path / "dataset.json"
    path.write_text(
        json.dumps(
            {
                "problems": [
                    {
                        "problem_name": "putnam_1962_a1",
                        "formal": "theorem putnam_1962_a1 : True := by trivial",
                        "informal_solution": "Fixture solution.",
                        "tags": ["algebra", "test"],
                    }
                ]
            }
        ),
        encoding="utf-8",
    )

    instances = list(FileBenchmark("putnam", path).instances())

    assert len(instances) == 1
    assert instances[0].id == "putnam_1962_a1"
    assert instances[0].payload["tags"] == ["algebra", "test"]
    assert instances[0].payload["informal_proof"] == "Fixture solution."

def test_file_benchmark_loads_arxivlean0326_fields(tmp_path: Path) -> None:
    path = tmp_path / "train.jsonl"
    path.write_text(
        json.dumps(
            {
                "problem_idx": 7,
                "problem": "For every n, prove a toy statement.",
                "answer": "Toy answer.",
                "formal_statement": "theorem arxivlean_toy : True := by trivial",
                "source": "2603.07991",
                "title": "A toy paper",
                "authors": "A. Author; B. Author",
            }
        ),
        encoding="utf-8",
    )

    instances = list(FileBenchmark("arxivlean0326", tmp_path, split="train").instances())

    assert [inst.id for inst in instances] == ["7"]
    payload = instances[0].payload
    assert payload["benchmark"] == "arxivlean0326"
    assert payload["source_id"] == "7"
    assert payload["informal_statement"] == "For every n, prove a toy statement."
    assert payload["informal_proof"] == "Toy answer."
    assert payload["source"] == "2603.07991"
    assert payload["title"] == "A toy paper"
    assert payload["authors"] == "A. Author; B. Author"

def test_file_benchmark_requires_formal_statement(tmp_path: Path) -> None:
    path = tmp_path / "bad.jsonl"
    path.write_text(json.dumps({"id": "missing_formal"}), encoding="utf-8")

    with pytest.raises(ValueError, match="missing formal statement"):
        list(FileBenchmark("minif2f", path).instances())

def test_registered_minif2f_and_putnam_tasks(tmp_path: Path) -> None:
    path = tmp_path / "test.jsonl"
    path.write_text(
        json.dumps({"id": "p1", "formal_statement": "theorem p1 : True := by trivial"}),
        encoding="utf-8",
    )

    assert "arxivlean0326" in list_tasks()
    assert "imo2025" in list_tasks()
    assert "minif2f" in list_tasks()
    assert "putnam" in list_tasks()
    imo2025 = build_task("imo2025", {"path": path, "split": "test"})
    minif2f = build_task("minif2f", {"path": path, "split": "test"})
    putnam = build_task("putnam", {"path": path})
    arxivlean = build_task("arxivlean0326", {"path": path, "split": "train"})

    assert [inst.id for inst in imo2025.instances()] == ["p1"]
    assert [inst.id for inst in minif2f.instances()] == ["p1"]
    assert [inst.id for inst in putnam.instances()] == ["p1"]
    assert [inst.id for inst in arxivlean.instances()] == ["p1"]

def test_echo_method_smokes_lean_payload(tmp_path: Path) -> None:
    path = tmp_path / "test.jsonl"
    path.write_text(
        json.dumps({"id": "p1", "formal_statement": "theorem p1 : True := by trivial"}),
        encoding="utf-8",
    )
    inst = next(iter(FileBenchmark("minif2f", path).instances()))

    result = build_method("echo").run(inst, tmp_path / "work")

    assert result.outcome == "failed"
    assert result.metrics["formal_chars"] == len("theorem p1 : True := by trivial")
    assert result.artifacts == {"formal_statement": "formal_statement.lean"}
    assert (tmp_path / "work" / "formal_statement.lean").read_text(encoding="utf-8") == (
        "theorem p1 : True := by trivial"
    )
