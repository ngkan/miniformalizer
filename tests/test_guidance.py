from pathlib import Path

from miniformalizer.autoformalization.common.guidance import (
    gather_informal_guidance,
    informal_guidance_block,
    informal_guidance_content_block,
)

def test_gather_informal_guidance_returns_file_index_without_reading(tmp_path: Path) -> None:
    project = tmp_path / "project"
    guidance = project / "informal_guidance"
    guidance.mkdir(parents=True)
    (guidance / "problem.md").write_text("problem text", encoding="utf-8")
    (guidance / "paper.tex").write_text("paper text", encoding="utf-8")
    (guidance / "ignored.json").write_text("{}", encoding="utf-8")

    files = gather_informal_guidance(project)

    assert [f.rel_path for f in files] == [
        "informal_guidance/paper.tex",
        "informal_guidance/problem.md",
    ]
    assert [f.size_bytes for f in files] == [len("paper text"), len("problem text")]

    block = informal_guidance_block(files)
    assert "informal_guidance/paper.tex" in block
    assert "informal_guidance/problem.md" in block
    assert "paper text" not in block
    assert "problem text" not in block

def test_gather_informal_guidance_absent_directory_is_empty(tmp_path: Path) -> None:
    assert gather_informal_guidance(tmp_path) == []
    assert informal_guidance_block([]) == ""

def test_content_block_inlines_file_contents(tmp_path: Path) -> None:
    project = tmp_path / "project"
    guidance = project / "informal_guidance"
    guidance.mkdir(parents=True)
    (guidance / "problem.md").write_text("the informal proof sketch", encoding="utf-8")

    files = gather_informal_guidance(project)
    block = informal_guidance_content_block(files)

    assert "informal_guidance/problem.md" in block
    assert "the informal proof sketch" in block
    assert informal_guidance_content_block([]) == ""

def test_content_block_truncates_per_file_and_marks_it(tmp_path: Path) -> None:
    project = tmp_path / "project"
    guidance = project / "informal_guidance"
    guidance.mkdir(parents=True)
    (guidance / "big.tex").write_text("Q" * 5000, encoding="utf-8")

    files = gather_informal_guidance(project)
    block = informal_guidance_content_block(files, max_chars_per_file=100)

    assert "… (truncated)" in block
    assert block.count("Q") == 100
