from pathlib import Path

from miniformalizer.tools.file_tools import scoped_file_tools

def _tool_by_name(tools: list, name: str):
    for tool in tools:
        if getattr(tool, "__name__", None) == name:
            return tool
    raise AssertionError(f"tool not found: {name}")

def test_scoped_grep_allows_lake_symlink_reads(tmp_path: Path) -> None:
    project = tmp_path / "project"
    packages = tmp_path / "shared" / "packages"
    project.mkdir()
    packages.mkdir(parents=True)
    (project / ".lake").mkdir()
    (project / ".lake" / "packages").symlink_to(packages, target_is_directory=True)
    (packages / "Example.lean").write_text("def circumcenter := 1\n", encoding="utf-8")

    grep = _tool_by_name(scoped_file_tools(project), "grep")

    result = grep("circumcenter", ".lake/packages", "*.lean")

    assert "Example.lean" in result
    assert "circumcenter" in result

def test_scoped_grep_root_also_searches_lake(tmp_path: Path) -> None:
    project = tmp_path / "project"
    packages = tmp_path / "shared" / "packages"
    project.mkdir()
    packages.mkdir(parents=True)
    (project / ".lake").mkdir()
    (project / ".lake" / "packages").symlink_to(packages, target_is_directory=True)
    (packages / "Example.lean").write_text("def circumcenter := 1\n", encoding="utf-8")

    grep = _tool_by_name(scoped_file_tools(project), "grep")

    result = grep("circumcenter", ".", "*.lean")

    assert ".lake/packages/Example.lean" in result
    assert "circumcenter" in result

def test_scoped_read_lines_allows_lake_symlink_reads(tmp_path: Path) -> None:
    project = tmp_path / "project"
    packages = tmp_path / "shared" / "packages"
    project.mkdir()
    packages.mkdir(parents=True)
    (project / ".lake").mkdir()
    (project / ".lake" / "packages").symlink_to(packages, target_is_directory=True)
    (packages / "Example.lean").write_text("line one\nline two\n", encoding="utf-8")

    read_lines = _tool_by_name(scoped_file_tools(project), "read_lines_file")

    result = read_lines(".lake/packages/Example.lean", 2, 2)

    assert "line two" in result

def test_scoped_grep_still_rejects_non_lake_escape(tmp_path: Path) -> None:
    project = tmp_path / "project"
    outside = tmp_path / "outside"
    project.mkdir()
    outside.mkdir()
    (outside / "Example.lean").write_text("def escaped := 1\n", encoding="utf-8")

    grep = _tool_by_name(scoped_file_tools(project), "grep")

    result = grep("escaped", "../outside", "*.lean")

    assert "path escapes the project root" in result

def test_scoped_read_rejects_lake_parent_escape(tmp_path: Path) -> None:
    project = tmp_path / "project"
    outside = tmp_path / "outside"
    project.mkdir()
    (project / ".lake").mkdir()
    outside.mkdir()
    (outside / "Example.lean").write_text("def escaped := 1\n", encoding="utf-8")

    read_lines = _tool_by_name(scoped_file_tools(project), "read_lines_file")

    result = read_lines(".lake/../../outside/Example.lean", 1, 1)

    assert "path escapes the project root" in result
