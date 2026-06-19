from __future__ import annotations

import asyncio
import inspect
import sys
from collections.abc import Awaitable, Callable, Iterable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .lean_diagnostics import count_sorry, find_lake_root, verify_file
from .lean_imports import toposort_lean_files

Runner = Callable[..., Any | Awaitable[Any]]
LogCallback = Callable[[str], None]

@dataclass(frozen=True)
class FormalizedFile:


    file_path: Path
    ran: bool
    remaining_sorry_before: int
    remaining_sorry_after: int
    result: Any = None
    solved: bool | None = None
    error: str | None = None
    skipped_reason: str | None = None

@dataclass(frozen=True)
class FormalizeProjectResult:


    project_dir: Path
    files: list[Path]
    results: list[FormalizedFile]

    @property
    def solved(self) -> bool:

        return bool(self.results) and all(
            r.error is None and r.solved is True for r in self.results
        )

    @property
    def n_files(self) -> int:
        return len(self.files)

    @property
    def n_ran(self) -> int:
        return sum(1 for r in self.results if r.ran)

    @property
    def n_errors(self) -> int:
        return sum(1 for r in self.results if r.error is not None)

    @property
    def remaining_sorry(self) -> int:
        return sum(r.remaining_sorry_after for r in self.results)

def _is_project_source(path: Path, project: Path) -> bool:
    try:
        rel = path.relative_to(project)
    except ValueError:
        return False
    return bool(rel.parts) and rel.parts[0] not in {".lake", "lake-packages"}

def _all_project_lean_files(project: Path) -> list[Path]:
    return sorted(
        (
            p.resolve()
            for p in project.rglob("*.lean")
            if _is_project_source(p.resolve(), project)
        ),
        key=lambda p: str(p.relative_to(project)),
    )

def _infer_solved(result: Any, remaining_sorry_after: int) -> bool | None:
    if isinstance(result, bool):
        return result and remaining_sorry_after == 0
    solved = getattr(result, "solved", None)
    if solved is not None:
        return bool(solved) and remaining_sorry_after == 0
    return True if remaining_sorry_after == 0 else None

def _runner_error(result: Any) -> str | None:
    for attr in ("integrity_error", "error"):
        value = getattr(result, attr, None)
        if value:
            return str(value)
    return None

def _emit(message: str, *, verbose: bool, log_callback: LogCallback | None) -> None:
    if log_callback is not None:
        log_callback(message)
    elif verbose:
        print(message, file=sys.stderr, flush=True)

async def _lean_verification_error(project: Path, file_path: Path) -> str | None:
    ok, diagnostics = await verify_file(file_path, project_dir=project)
    if ok:
        return None
    messages = [d.message for d in diagnostics if d.severity == "error"]
    if not messages:
        messages = [d.message for d in diagnostics]
    detail = "; ".join(m for m in messages[:3] if m)
    if len(messages) > 3:
        detail = f"{detail}; ..."
    return f"Lean verification failed{f': {detail}' if detail else ''}"

async def _call_runner(
    runner_: Runner, project: Path, file_path: Path, kwargs: dict[str, Any]
) -> Any:
    if inspect.iscoroutinefunction(runner_):
        return await runner_(project_dir=project, target_file=file_path, **kwargs)
    result = await asyncio.to_thread(
        runner_, project_dir=project, target_file=file_path, **kwargs
    )
    if inspect.isawaitable(result):
        return await result
    return result

async def formalize_project_async(
    project_dir: str | Path,
    runner_: Runner,
    *,
    roots: Iterable[str | Path] | None = None,
    runner_kwargs: dict[str, Any] | None = None,
    skip_no_sorry: bool = True,
    stop_on_error: bool = False,
    include_external: bool = False,
    verify_no_sorry: bool = True,
    dependency_timeout: float = 30.0,
    verbose: bool = False,
    log_callback: LogCallback | None = None,
) -> FormalizeProjectResult:

    raw_project = Path(project_dir)
    project = (
        raw_project.resolve()
        if (raw_project / "lakefile.toml").exists()
        or (raw_project / "lakefile.lean").exists()
        else find_lake_root(raw_project)
    )
    kwargs = dict(runner_kwargs or {})

    root_files = list(roots) if roots is not None else _all_project_lean_files(project)
    _emit(
        f"[formalize_project] discovering topo order from {len(root_files)} root file(s)",
        verbose=verbose,
        log_callback=log_callback,
    )
    ordered = toposort_lean_files(
        root_files,
        project_dir=project,
        include_external=include_external,
        timeout=dependency_timeout,
    )
    _emit(
        f"[formalize_project] topo order contains {len(ordered)} file(s)",
        verbose=verbose,
        log_callback=log_callback,
    )

    outcomes: list[FormalizedFile] = []
    total = len(ordered)
    for index, file_path in enumerate(ordered, start=1):
        rel = file_path.relative_to(project) if file_path.is_relative_to(project) else file_path
        before = count_sorry(file_path.read_text(encoding="utf-8"))
        if skip_no_sorry and before == 0:
            error = (
                await _lean_verification_error(project, file_path)
                if verify_no_sorry
                else None
            )
            solved = error is None
            _emit(
                f"[formalize_project] [{index}/{total}] skip {rel} "
                f"(no sorry, solved={solved})",
                verbose=verbose,
                log_callback=log_callback,
            )
            outcomes.append(
                FormalizedFile(
                    file_path=file_path,
                    ran=False,
                    remaining_sorry_before=0,
                    remaining_sorry_after=0,
                    solved=solved,
                    error=error,
                    skipped_reason="no sorry",
                )
            )
            if error is not None and stop_on_error:
                break
            continue

        _emit(
            f"[formalize_project] [{index}/{total}] run {rel} (sorry={before})",
            verbose=verbose,
            log_callback=log_callback,
        )
        try:
            result = await _call_runner(runner_, project, file_path, kwargs)
        except Exception as exc:
            after = count_sorry(file_path.read_text(encoding="utf-8"))
            error = f"{type(exc).__name__}: {exc}"
            _emit(
                f"[formalize_project] [{index}/{total}] error {rel}: {error}",
                verbose=verbose,
                log_callback=log_callback,
            )
            outcomes.append(
                FormalizedFile(
                    file_path=file_path,
                    ran=True,
                    remaining_sorry_before=before,
                    remaining_sorry_after=after,
                    error=error,
                    solved=False,
                )
            )
            if stop_on_error:
                raise
            continue

        after = count_sorry(file_path.read_text(encoding="utf-8"))
        solved = _infer_solved(result, after)
        error = _runner_error(result)
        if error is not None:
            solved = False
        if error is None:
            error = await _lean_verification_error(project, file_path)
            if error is not None:
                solved = False
        _emit(
            f"[formalize_project] [{index}/{total}] done {rel} "
            f"solved={solved} sorry={before}->{after}",
            verbose=verbose,
            log_callback=log_callback,
        )
        outcomes.append(
            FormalizedFile(
                file_path=file_path,
                ran=True,
                remaining_sorry_before=before,
                remaining_sorry_after=after,
                result=result,
                solved=solved,
                error=error,
            )
        )
        if error is not None and stop_on_error:
            break

    final = FormalizeProjectResult(project_dir=project, files=ordered, results=outcomes)
    _emit(
        "[formalize_project] finished "
        f"ran={final.n_ran}/{final.n_files} errors={final.n_errors} "
        f"remaining_sorry={final.remaining_sorry} solved={final.solved}",
        verbose=verbose,
        log_callback=log_callback,
    )
    return final

def formalize_project(
    project_dir: str | Path,
    runner_: Runner,
    *,
    roots: Iterable[str | Path] | None = None,
    runner_kwargs: dict[str, Any] | None = None,
    skip_no_sorry: bool = True,
    stop_on_error: bool = False,
    include_external: bool = False,
    verify_no_sorry: bool = True,
    dependency_timeout: float = 30.0,
    verbose: bool = False,
    log_callback: LogCallback | None = None,
) -> FormalizeProjectResult:

    return asyncio.run(
        formalize_project_async(
            project_dir,
            runner_,
            roots=roots,
            runner_kwargs=runner_kwargs,
            skip_no_sorry=skip_no_sorry,
            stop_on_error=stop_on_error,
            include_external=include_external,
            verify_no_sorry=verify_no_sorry,
            dependency_timeout=dependency_timeout,
            verbose=verbose,
            log_callback=log_callback,
        )
    )
