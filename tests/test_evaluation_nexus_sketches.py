from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from evaluation.create_nexus_sketches import make_nexus_sketch, write_dataset_sketches
from miniformalizer.autoformalization.harnesses.nexus.markers import parse_regions

def test_make_nexus_sketch_wraps_answer_and_proof_regions() -> None:
    sketch = make_nexus_sketch(
        {
            "id": "toy_problem",
            "header": "import Mathlib\n\nabbrev toy_answer : Prop := sorry",
            "formal_statement": "theorem toy_problem : toy_answer :=\nsorry",
            "informal_statement": "A tiny benchmark fixture.",
        },
        source_name="fixture.jsonl",
    )

    regions = parse_regions(sketch)

    assert [region.kind for region in regions] == ["block", "value", "block"]
    assert sketch.index("import Mathlib") < sketch.index("-- EVOLVE-BLOCK-START")
    assert "-- NEXUS-" not in sketch
    assert "  -- EVOLVE-VALUE-START\n  sorry\n  -- EVOLVE-VALUE-END" in sketch
    assert "-- EVOLVE-BLOCK-START\nsorry\n-- EVOLVE-BLOCK-END" in sketch
    assert "import Mathlib" in sketch

def test_write_dataset_sketches_creates_one_lean_file_per_jsonl_row(tmp_path: Path) -> None:
    source = tmp_path / "bench.jsonl"
    source.write_text(
        json.dumps(
            {
                "id": "suite/problem 1",
                "header": "import Mathlib",
                "formal_statement": "theorem p : True := by\n  sorry",
            }
        )
        + "\n",
        encoding="utf-8",
    )

    written = write_dataset_sketches(source, tmp_path / "sketches")

    assert [path.name for path in written] == ["suite_problem_1.lean"]
    sketch = written[0].read_text(encoding="utf-8")
    assert "-- NEXUS-" not in sketch
    assert "  -- EVOLVE-BLOCK-START\n  sorry\n  -- EVOLVE-BLOCK-END" in sketch
    assert len(parse_regions(sketch)) == 2
