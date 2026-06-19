from __future__ import annotations

import subprocess
from pathlib import Path

import pytest

from miniformalizer.autoformalization.common.lean_imports import (
    LeanImportGraphError,
    lean_src_deps,
    toposort_lean_files,
)

def _project(tmp_path: Path) -> Path:
    project = tmp_path / "proj"
    project.mkdir()
    (project / "lakefile.toml").write_text('name = "proj"\n', encoding="utf-8")
    return project

def test_lean_src_deps_filters_external_and_uses_project_relative_path(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "A.lean"
    local_dep = project / "B.lean"
    external_dep = tmp_path / "toolchain" / "Init.lean"
    lake_package_dep = (
        project / ".lake" / "packages" / "mathlib" / "Mathlib" / "Tactic.lean"
    )
    calls: list[tuple[list[str], Path]] = []

    def fake_run(cmd, *, cwd, capture_output, text, timeout):
        calls.append((cmd, cwd))
        return subprocess.CompletedProcess(
            cmd,
            0,
            stdout=f"{external_dep}\n{lake_package_dep}\n{local_dep}\n",
            stderr="",
        )

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.lean_imports.subprocess.run",
        fake_run,
    )

    assert lean_src_deps(target, project_dir=project) == [local_dep.resolve()]
    assert calls == [
        (["lake", "env", "lean", "--src-deps", "A.lean"], project.resolve())
    ]

def test_lean_src_deps_can_infer_lake_root(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    nested = project / "Foo" / "A.lean"
    dep = project / "Foo" / "B.lean"
    nested.parent.mkdir()

    def fake_run(cmd, *, cwd, capture_output, text, timeout):
        assert cmd[-1] == "Foo/A.lean"
        assert cwd == project.resolve()
        return subprocess.CompletedProcess(cmd, 0, stdout=f"{dep}\n", stderr="")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.lean_imports.subprocess.run",
        fake_run,
    )

    assert lean_src_deps(nested) == [dep.resolve()]

def test_toposort_lean_files_returns_dependencies_before_importers(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    graph = {
        "A.lean": ["C.lean", "B.lean"],
        "B.lean": ["D.lean"],
        "C.lean": ["D.lean"],
        "D.lean": [],
    }

    def fake_run(cmd, *, cwd, capture_output, text, timeout):
        deps = "\n".join(str(project / dep) for dep in graph[cmd[-1]])
        return subprocess.CompletedProcess(cmd, 0, stdout=deps, stderr="")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.lean_imports.subprocess.run",
        fake_run,
    )

    ordered = toposort_lean_files(["A.lean"], project_dir=project)
    assert [path.relative_to(project.resolve()) for path in ordered] == [
        Path("D.lean"),
        Path("B.lean"),
        Path("C.lean"),
        Path("A.lean"),
    ]

def test_lean_src_deps_failure_reports_lean_output(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)

    def fake_run(cmd, *, cwd, capture_output, text, timeout):
        return subprocess.CompletedProcess(
            cmd,
            1,
            stdout="",
            stderr="unknown module prefix 'Foo'",
        )

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.lean_imports.subprocess.run",
        fake_run,
    )

    with pytest.raises(LeanImportGraphError, match="unknown module prefix 'Foo'"):
        lean_src_deps(project / "A.lean", project_dir=project)
