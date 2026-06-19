from __future__ import annotations

import asyncio
from pathlib import Path

import pytest

from miniformalizer.autoformalization.harnesses.simple_prover.runner import (
    SimpleResult,
    _resolve_project_and_target,
    _simple_prover_stop_hooks,
    run_simple_prover_in_dir,
    run_simple_prover_transactional_in_dir,
)
from miniformalizer.autoformalization.common.runner_transaction import FileVerification
from miniformalizer.agent_sdk.session import Session

def _project(tmp_path: Path) -> Path:
    project = tmp_path / "proj"
    project.mkdir()
    (project / "lakefile.toml").write_text('name = "proj"\n', encoding="utf-8")
    return project

def test_simple_prover_accepts_relative_target_inside_project(tmp_path: Path) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : True := by trivial\n", encoding="utf-8")

    resolved_project, resolved_target = _resolve_project_and_target(project, "Target.lean")

    assert resolved_project == project.resolve()
    assert resolved_target == target.resolve()

def test_simple_prover_rejects_absolute_target_outside_project(tmp_path: Path) -> None:
    project = _project(tmp_path)
    outside = tmp_path / "Outside.lean"
    outside.write_text("theorem outside : True := by trivial\n", encoding="utf-8")

    with pytest.raises(ValueError, match="target file must be inside the project root"):
        _resolve_project_and_target(project, outside)

def test_simple_prover_fails_when_agent_changes_statement(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text("theorem target : False := by\n  sorry\n", encoding="utf-8")

    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.build_simple_prover",
        lambda **kwargs: object(),
    )

    async def run_agent(agent, prompt: str, *, verbose: bool = True) -> None:
        target.write_text("theorem target : True := by\n  trivial\n", encoding="utf-8")

    async def verify_file(file_path: Path, *, project_dir: Path | None = None):
        return True, []

    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.run_agent",
        run_agent,
    )
    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.verify_file",
        verify_file,
    )

    result = run_simple_prover_in_dir(project, target_file="Target.lean", verbose=False)

    assert result.solved is False
    assert result.remaining_sorry == 0
    assert result.n_errors == 0
    assert result.integrity_error == (
        "Lean integrity failed: changed declaration header target"
    )

def test_simple_prover_accept_stop_rejects_unsolved_target(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    before = "theorem target : True := by\n  sorry\n"
    target.write_text(before, encoding="utf-8")

    async def verify_file(file_path: Path, *, project_dir: Path | None = None):
        return True, []

    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.verify_file",
        verify_file,
    )

    accept_stop, _ = _simple_prover_stop_hooks(
        target=target,
        project_dir=project,
        before_text=before,
    )
    session = Session()

    accepted = asyncio.run(accept_stop(object(), session))

    assert accepted is False
    assert session.state["_simple_prover_last_validation"]["remaining_sorry"] == 1
    assert session.state["_simple_prover_stop_rejected"]["solved"] is False

def test_simple_prover_on_iteration_end_stops_when_target_solved(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    before = "theorem target : True := by\n  sorry\n"
    target.write_text("theorem target : True := by\n  trivial\n", encoding="utf-8")

    async def verify_file(file_path: Path, *, project_dir: Path | None = None):
        return True, []

    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.verify_file",
        verify_file,
    )

    _, on_iteration_end = _simple_prover_stop_hooks(
        target=target,
        project_dir=project,
        before_text=before,
    )
    session = Session()

    should_stop = asyncio.run(on_iteration_end(session, 1, object()))

    assert should_stop is True
    assert session.state["_simple_prover_last_validation"]["solved"] is True

def _fake_verify_for_text(target: Path):
    async def verify_compilable(file_path: Path, *, project_dir: Path, timeout: float = 120.0):
        text = target.read_text(encoding="utf-8")
        if "BROKEN" in text:
            return FileVerification(
                ok=False,
                n_errors=1,
                remaining_sorry=text.count("sorry"),
                error="Lean verification failed: synthetic broken file",
            )
        return FileVerification(
            ok=True,
            n_errors=0,
            remaining_sorry=text.count("sorry"),
        )

    return verify_compilable

def test_transactional_simple_prover_rolls_back_uncompilable_attempt(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    original = "theorem target : True := by\n  sorry\n"
    target.write_text(original, encoding="utf-8")

    async def run_simple_prover_in_dir_async(project_dir: Path, **kwargs):
        target.write_text("theorem target : True := by\n  BROKEN\n  sorry\n", encoding="utf-8")
        return SimpleResult(False, target, project, remaining_sorry=1, n_errors=1)

    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.run_simple_prover_in_dir_async",
        run_simple_prover_in_dir_async,
    )
    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.verify_compilable",
        _fake_verify_for_text(target),
    )

    result = run_simple_prover_transactional_in_dir(
        project,
        target_file="Target.lean",
        max_attempts=1,
        verbose=False,
    )

    assert target.read_text(encoding="utf-8") == original
    assert result.solved is False
    assert result.remaining_sorry == 1
    assert result.n_errors == 0

def test_transactional_simple_prover_keeps_compilable_partial_progress(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    target.write_text(
        "theorem target : True := by\n  have h : True := by\n    sorry\n  exact h\n",
        encoding="utf-8",
    )

    async def run_simple_prover_in_dir_async(project_dir: Path, **kwargs):
        target.write_text(
            "theorem target : True := by\n  have h : True := by\n    trivial\n  have h2 : True := by\n    sorry\n  exact h\n",
            encoding="utf-8",
        )
        return SimpleResult(False, target, project, remaining_sorry=1, n_errors=0)

    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.run_simple_prover_in_dir_async",
        run_simple_prover_in_dir_async,
    )
    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.verify_compilable",
        _fake_verify_for_text(target),
    )

    result = run_simple_prover_transactional_in_dir(
        project,
        target_file="Target.lean",
        max_attempts=1,
        verbose=False,
    )

    assert "h2" in target.read_text(encoding="utf-8")
    assert result.solved is False
    assert result.remaining_sorry == 1
    assert result.n_errors == 0

def test_transactional_simple_prover_rolls_back_integrity_violation(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    target = project / "Target.lean"
    original = "theorem target : False := by\n  sorry\n"
    target.write_text(original, encoding="utf-8")

    async def run_simple_prover_in_dir_async(project_dir: Path, **kwargs):
        target.write_text("theorem target : True := by\n  trivial\n", encoding="utf-8")
        return SimpleResult(True, target, project, remaining_sorry=0, n_errors=0)

    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.run_simple_prover_in_dir_async",
        run_simple_prover_in_dir_async,
    )
    monkeypatch.setattr(
        "miniformalizer.autoformalization.harnesses.simple_prover.runner.verify_compilable",
        _fake_verify_for_text(target),
    )

    result = run_simple_prover_transactional_in_dir(
        project,
        target_file="Target.lean",
        max_attempts=1,
        verbose=False,
    )

    assert target.read_text(encoding="utf-8") == original
    assert result.solved is False
    assert result.integrity_error == (
        "Lean integrity failed: changed declaration header target"
    )
