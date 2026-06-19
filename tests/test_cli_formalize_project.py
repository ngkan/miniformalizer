from __future__ import annotations

import importlib
import json
from pathlib import Path

import pytest

from miniformalizer.autoformalization.common.project_formalizer import (
    FormalizedFile,
    FormalizeProjectResult,
)

def _project(tmp_path: Path) -> Path:
    project = tmp_path / "proj"
    project.mkdir()
    (project / "lakefile.toml").write_text('name = "proj"\n', encoding="utf-8")
    (project / "A.lean").write_text("theorem a : True := by trivial\n", encoding="utf-8")
    return project

def test_formalize_project_cli_dispatches_to_project_formalizer(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    cli = importlib.import_module("miniformalizer.cli.main")
    common = importlib.import_module("miniformalizer.autoformalization.common")
    simple_prover = importlib.import_module(
        "miniformalizer.autoformalization.harnesses.simple_prover"
    )
    project = _project(tmp_path)
    json_out = tmp_path / "result.json"
    calls: list[dict[str, object]] = []
    observer = object()

    def runner(project_dir: Path, *, target_file: Path, **kwargs: object) -> bool:
        return True

    def formalize_project(project_dir, runner_, **kwargs):
        calls.append(
            {
                "project_dir": project_dir,
                "runner": runner_,
                **kwargs,
            }
        )
        return FormalizeProjectResult(
            project_dir=project.resolve(),
            files=[project.resolve() / "A.lean"],
            results=[
                FormalizedFile(
                    file_path=project.resolve() / "A.lean",
                    ran=False,
                    remaining_sorry_before=0,
                    remaining_sorry_after=0,
                    solved=True,
                )
            ],
        )

    monkeypatch.setattr(simple_prover, "run_simple_prover_transactional_in_dir", runner)
    monkeypatch.setattr(common, "formalize_project", formalize_project)
    monkeypatch.setattr(
        "miniformalizer.agent_sdk.observers.maybe_create_project_mlflow_observer",
        lambda *args, **kwargs: observer,
    )
    monkeypatch.setattr(
        "miniformalizer.agent_sdk.config.get_config",
        lambda hydra_overrides=None: None,
    )
    monkeypatch.setattr(
        "sys.argv",
        [
            "miniformalizer",
            "formalize-project",
            str(project),
            "--root",
            "A.lean",
            "--root",
            "B.lean",
            "--model",
            "test-model",
            "--max-outer-iters",
            "2",
            "--max-inner-iters",
            "3",
            "--max-file-attempts",
            "4",
            "--dependency-timeout",
            "4.5",
            "--stop-on-error",
            "--quiet",
            "--json",
            str(json_out),
        ],
    )

    assert cli.main() == 0
    assert len(calls) == 1
    call = calls[0]
    assert call["project_dir"] == project.resolve()
    assert call["runner"] is runner
    assert call["roots"] == ["A.lean", "B.lean"]
    assert call["stop_on_error"] is True
    assert call["dependency_timeout"] == 4.5
    assert call["verbose"] is False
    assert call["runner_kwargs"] == {
        "model": "test-model",
        "max_outer_iterations": 2,
        "max_inner_iterations": 3,
        "max_attempts": 4,
        "verbose": False,
        "observer": observer,
    }
    assert json.loads(json_out.read_text(encoding="utf-8"))["project_dir"] == str(
        project.resolve()
    )

def test_formalize_project_cli_blueprint_harness(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    cli = importlib.import_module("miniformalizer.cli.main")
    common = importlib.import_module("miniformalizer.autoformalization.common")
    blueprint = importlib.import_module(
        "miniformalizer.autoformalization.harnesses.blueprint_architect"
    )
    project = _project(tmp_path)
    calls: list[dict[str, object]] = []
    observer = object()

    async def runner(project_dir: Path, *, target_file: Path, **kwargs: object):
        return True

    def formalize_project(project_dir, runner_, **kwargs):
        calls.append({"project_dir": project_dir, "runner": runner_, **kwargs})
        return FormalizeProjectResult(
            project_dir=project.resolve(),
            files=[project.resolve() / "A.lean"],
            results=[
                FormalizedFile(
                    file_path=project.resolve() / "A.lean",
                    ran=True,
                    remaining_sorry_before=1,
                    remaining_sorry_after=0,
                    solved=True,
                )
            ],
        )

    monkeypatch.setattr(blueprint, "run_blueprint_in_dir", runner)
    monkeypatch.setattr(common, "formalize_project", formalize_project)
    monkeypatch.setattr(
        "miniformalizer.agent_sdk.observers.maybe_create_project_mlflow_observer",
        lambda *args, **kwargs: observer,
    )
    monkeypatch.setattr(
        "miniformalizer.agent_sdk.config.get_config",
        lambda hydra_overrides=None: None,
    )
    monkeypatch.setattr(
        "sys.argv",
        [
            "miniformalizer",
            "formalize-project",
            str(project),
            "--harness",
            "blueprint",
            "--model",
            "test-model",
            "--max-outer-iters",
            "2",
            "--node-concurrency",
            "4",
        ],
    )

    assert cli.main() == 0
    assert len(calls) == 1
    call = calls[0]
    assert call["runner"] is runner
    assert call["runner_kwargs"] == {
        "model": "test-model",
        "goal": "all",
        "max_iterations": 2,
        "node_concurrency": 4,
        "observer": observer,
    }

def test_formalize_project_cli_returns_one_when_not_solved(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    cli = importlib.import_module("miniformalizer.cli.main")
    common = importlib.import_module("miniformalizer.autoformalization.common")
    project = _project(tmp_path)

    def formalize_project(project_dir, runner_, **kwargs):
        return FormalizeProjectResult(
            project_dir=project.resolve(),
            files=[project.resolve() / "A.lean"],
            results=[
                FormalizedFile(
                    file_path=project.resolve() / "A.lean",
                    ran=True,
                    remaining_sorry_before=1,
                    remaining_sorry_after=1,
                    solved=False,
                )
            ],
        )

    monkeypatch.setattr(common, "formalize_project", formalize_project)
    monkeypatch.setattr("sys.argv", ["miniformalizer", "formalize-project", str(project)])

    assert cli.main() == 1
