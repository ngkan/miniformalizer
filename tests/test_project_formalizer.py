from __future__ import annotations

import asyncio
from dataclasses import dataclass
from pathlib import Path

import pytest

from miniformalizer.autoformalization.common.lean_diagnostics import Diagnostic, Range
from miniformalizer.autoformalization.common.project_formalizer import (
    formalize_project,
    formalize_project_async,
)

@dataclass
class RunnerResult:
    solved: bool
    integrity_error: str | None = None

@pytest.fixture(autouse=True)
def _verify_file_ok(monkeypatch: pytest.MonkeyPatch) -> None:
    async def verify_file(file_path: Path, *, project_dir: Path | None = None):
        return True, []

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.verify_file",
        verify_file,
    )

def _project(tmp_path: Path) -> Path:
    project = tmp_path / "proj"
    project.mkdir()
    (project / "lakefile.toml").write_text('name = "proj"\n', encoding="utf-8")
    return project

def test_formalize_project_applies_runner_in_topo_order(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    dep = project / "Dep.lean"
    main = project / "Main.lean"
    dep.write_text("theorem dep : True := by\n  sorry\n", encoding="utf-8")
    main.write_text("import Dep\n\ntheorem main : True := by\n  sorry\n", encoding="utf-8")
    calls: list[Path] = []

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [dep.resolve(), main.resolve()],
    )

    def runner_(project_dir: Path, target_file: Path) -> RunnerResult:
        calls.append(target_file)
        target_file.write_text(
            target_file.read_text(encoding="utf-8").replace("sorry", "trivial"),
            encoding="utf-8",
        )
        return RunnerResult(solved=True)

    result = formalize_project(project, runner_, roots=["Main.lean"])

    assert calls == [dep.resolve(), main.resolve()]
    assert result.solved is True
    assert result.n_ran == 2
    assert result.remaining_sorry == 0

def test_formalize_project_skips_files_without_sorry(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    done = project / "Done.lean"
    todo = project / "Todo.lean"
    done.write_text("theorem done : True := by trivial\n", encoding="utf-8")
    todo.write_text("theorem todo : True := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [done.resolve(), todo.resolve()],
    )

    def runner_(project_dir: Path, target_file: Path) -> bool:
        target_file.write_text("theorem todo : True := by trivial\n", encoding="utf-8")
        return True

    result = formalize_project(project, runner_, roots=["Todo.lean"])

    assert [r.ran for r in result.results] == [False, True]
    assert result.results[0].skipped_reason == "no sorry"
    assert result.solved is True

def test_formalize_project_async_accepts_async_runner(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : True := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [target.resolve()],
    )

    async def runner_(project_dir: Path, target_file: Path) -> bool:
        target_file.write_text("theorem target : True := by trivial\n", encoding="utf-8")
        return True

    result = asyncio.run(formalize_project_async(project, runner_, roots=["Target.lean"]))

    assert result.solved is True
    assert result.results[0].ran is True

def test_formalize_project_records_runner_errors(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : True := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [target.resolve()],
    )

    def runner_(project_dir: Path, target_file: Path) -> bool:
        raise RuntimeError("prover failed")

    result = formalize_project(project, runner_, roots=["Target.lean"])

    assert result.solved is False
    assert result.n_errors == 1
    assert result.results[0].error == "RuntimeError: prover failed"

def test_formalize_project_accepts_sync_runner_that_owns_asyncio_run(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : True := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [target.resolve()],
    )

    async def solve(target_file: Path) -> bool:
        target_file.write_text("theorem target : True := by trivial\n", encoding="utf-8")
        return True

    def runner_(project_dir: Path, target_file: Path) -> bool:
        return asyncio.run(solve(target_file))

    result = formalize_project(project, runner_, roots=["Target.lean"])

    assert result.solved is True
    assert result.n_ran == 1

def test_formalize_project_reports_progress_to_callback(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : True := by\n  sorry\n", encoding="utf-8")
    messages: list[str] = []

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [target.resolve()],
    )

    def runner_(project_dir: Path, target_file: Path) -> bool:
        target_file.write_text("theorem target : True := by trivial\n", encoding="utf-8")
        return True

    formalize_project(
        project,
        runner_,
        roots=["Target.lean"],
        log_callback=messages.append,
    )

    assert messages == [
        "[formalize_project] discovering topo order from 1 root file(s)",
        "[formalize_project] topo order contains 1 file(s)",
        "[formalize_project] [1/1] run Target.lean (sorry=1)",
        "[formalize_project] [1/1] done Target.lean solved=True sorry=1->0",
        "[formalize_project] finished ran=1/1 errors=0 remaining_sorry=0 solved=True",
    ]

def test_formalize_project_verifies_skipped_no_sorry_files(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    broken = project / "Broken.lean"
    broken.write_text("theorem broken : False := by trivial\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [broken.resolve()],
    )

    async def verify_file(file_path: Path, *, project_dir: Path | None = None):
        return False, [Diagnostic(Range.from_line(0), "error", "type mismatch")]

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.verify_file",
        verify_file,
    )

    result = formalize_project(project, lambda **kwargs: True, roots=["Broken.lean"])

    assert result.solved is False
    assert result.n_errors == 1
    assert result.results[0].ran is False
    assert result.results[0].solved is False
    assert result.results[0].error == "Lean verification failed: type mismatch"

def test_formalize_project_can_skip_no_sorry_verification_for_speed(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : True := by trivial\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [target.resolve()],
    )

    async def verify_file(file_path: Path, *, project_dir: Path | None = None):
        raise AssertionError("verify_file should not be called")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.verify_file",
        verify_file,
    )

    result = formalize_project(
        project,
        lambda **kwargs: True,
        roots=["Target.lean"],
        verify_no_sorry=False,
    )

    assert result.solved is True
    assert result.results[0].ran is False
    assert result.results[0].error is None

def test_formalize_project_verifies_runner_output_before_solving(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : True := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [target.resolve()],
    )

    async def verify_file(file_path: Path, *, project_dir: Path | None = None):
        return False, [Diagnostic(Range.from_line(0), "error", "unknown identifier")]

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.verify_file",
        verify_file,
    )

    def runner_(project_dir: Path, target_file: Path) -> bool:
        target_file.write_text("theorem target : True := by trivial\n", encoding="utf-8")
        return True

    result = formalize_project(project, runner_, roots=["Target.lean"])

    assert result.solved is False
    assert result.n_errors == 1
    assert result.results[0].ran is True
    assert result.results[0].solved is False
    assert result.results[0].error == "Lean verification failed: unknown identifier"

def test_formalize_project_verifies_runner_output_even_with_remaining_sorry(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : True := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [target.resolve()],
    )

    async def verify_file(file_path: Path, *, project_dir: Path | None = None):
        return False, [Diagnostic(Range.from_line(1), "error", "unknown identifier")]

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.verify_file",
        verify_file,
    )

    def runner_(project_dir: Path, target_file: Path) -> RunnerResult:
        target_file.write_text(
            "theorem target : True := by\n  exact missing\n  sorry\n",
            encoding="utf-8",
        )
        return RunnerResult(solved=False)

    result = formalize_project(project, runner_, roots=["Target.lean"])

    assert result.solved is False
    assert result.n_errors == 1
    assert result.results[0].remaining_sorry_after == 1
    assert result.results[0].solved is False
    assert result.results[0].error == "Lean verification failed: unknown identifier"

def test_formalize_project_stop_on_error_stops_after_verification_failure(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    broken = project / "Broken.lean"
    later = project / "Later.lean"
    broken.write_text("theorem broken : False := by trivial\n", encoding="utf-8")
    later.write_text("theorem later : True := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [broken.resolve(), later.resolve()],
    )

    async def verify_file(file_path: Path, *, project_dir: Path | None = None):
        return False, [Diagnostic(Range.from_line(0), "error", "type mismatch")]

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.verify_file",
        verify_file,
    )

    def runner_(project_dir: Path, target_file: Path) -> bool:
        raise AssertionError("runner should not reach later files")

    result = formalize_project(
        project,
        runner_,
        roots=["Later.lean"],
        stop_on_error=True,
    )

    assert result.solved is False
    assert len(result.results) == 1
    assert result.results[0].file_path == broken.resolve()
    assert result.results[0].ran is False
    assert result.results[0].error == "Lean verification failed: type mismatch"

def test_formalize_project_records_runner_integrity_errors(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : True := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.common.project_formalizer.toposort_lean_files",
        lambda roots, **kwargs: [target.resolve()],
    )

    def runner_(project_dir: Path, target_file: Path) -> RunnerResult:
        target_file.write_text("theorem target : True := by trivial\n", encoding="utf-8")
        return RunnerResult(
            solved=False,
            integrity_error="Lean integrity failed: changed declaration header target",
        )

    result = formalize_project(project, runner_, roots=["Target.lean"])

    assert result.solved is False
    assert result.n_errors == 1
    assert result.results[0].error == (
        "Lean integrity failed: changed declaration header target"
    )
