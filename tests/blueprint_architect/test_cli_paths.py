from __future__ import annotations

from pathlib import Path

from miniformalizer.autoformalization.harnesses.blueprint_architect.__main__ import (
    _resolve_project_and_module,
)

def _lake_project(tmp_path: Path) -> tuple[Path, Path]:
    project = tmp_path / "blueprint_runs" / "imo_2025_p1_architect"
    module = project / "EvalBench" / "Benchmark.lean"
    module.parent.mkdir(parents=True)
    (project / "lakefile.toml").write_text("name = \"EvalBench\"\n")
    module.write_text("theorem t : True := by trivial\n")
    return project, module

def test_module_only_cli_path_is_not_resolved_relative_to_discovered_project(
    tmp_path: Path,
    monkeypatch,
) -> None:
    project, module = _lake_project(tmp_path)
    monkeypatch.chdir(tmp_path)

    got_project, got_module = _resolve_project_and_module(
        None,
        "blueprint_runs/imo_2025_p1_architect/EvalBench/Benchmark.lean",
    )

    assert got_project == project.resolve()
    assert got_module == module.resolve()

def test_explicit_project_accepts_cwd_relative_module_with_project_prefix(
    tmp_path: Path,
    monkeypatch,
) -> None:
    project, module = _lake_project(tmp_path)
    monkeypatch.chdir(tmp_path)

    got_project, got_module = _resolve_project_and_module(
        str(project),
        "blueprint_runs/imo_2025_p1_architect/EvalBench/Benchmark.lean",
    )

    assert got_project == project.resolve()
    assert got_module == module.resolve()

def test_explicit_project_accepts_project_relative_module(tmp_path: Path) -> None:
    project, module = _lake_project(tmp_path)

    got_project, got_module = _resolve_project_and_module(
        str(project),
        "EvalBench/Benchmark.lean",
    )

    assert got_project == project.resolve()
    assert got_module == module.resolve()
