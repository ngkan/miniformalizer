from __future__ import annotations

import subprocess
from collections import defaultdict, deque
from pathlib import Path
from typing import Iterable

from .lean_diagnostics import find_lake_root

class LeanImportGraphError(RuntimeError):
    pass

def _is_relative_to(path: Path, parent: Path) -> bool:
    try:
        path.relative_to(parent)
    except ValueError:
        return False
    return True

def _is_project_source(path: Path, project_dir: Path) -> bool:
    try:
        rel = path.relative_to(project_dir)
    except ValueError:
        return False
    return bool(rel.parts) and rel.parts[0] not in {".lake", "lake-packages"}

def _command_path(path: Path, project_dir: Path) -> str:
    if _is_relative_to(path, project_dir):
        return str(path.relative_to(project_dir))
    return str(path)

def _sort_key(project_dir: Path, path: Path) -> str:
    if _is_relative_to(path, project_dir):
        return str(path.relative_to(project_dir))
    return str(path)

def lean_src_deps(
    file_path: str | Path,
    *,
    project_dir: str | Path | None = None,
    include_external: bool = False,
    timeout: float = 30.0,
) -> list[Path]:

    raw_path = Path(file_path)
    if project_dir is not None:
        project = Path(project_dir).resolve()
        file_path = (
            raw_path if raw_path.is_absolute() else project / raw_path
        ).resolve()
    else:
        file_path = raw_path.resolve()
        project = find_lake_root(file_path)
    cmd = ["lake", "env", "lean", "--src-deps", _command_path(file_path, project)]

    try:
        proc = subprocess.run(
            cmd,
            cwd=project,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        raise LeanImportGraphError(
            f"`lake env lean --src-deps` timed out after {timeout}s for {file_path}"
        ) from exc
    except FileNotFoundError as exc:
        raise LeanImportGraphError("`lake` not found on PATH") from exc

    if proc.returncode != 0:
        raw = (proc.stdout + proc.stderr).strip()
        detail = f"\n{raw}" if raw else ""
        raise LeanImportGraphError(
            f"`lake env lean --src-deps` failed for {file_path}{detail}"
        )

    deps: list[Path] = []
    seen: set[Path] = set()
    for line in proc.stdout.splitlines():
        dep = Path(line.strip())
        if not dep:
            continue
        dep = dep.resolve()
        if dep.suffix != ".lean":
            continue
        if dep == file_path:
            continue
        if not include_external and not _is_project_source(dep, project):
            continue
        if dep not in seen:
            deps.append(dep)
            seen.add(dep)
    return deps

def toposort_lean_files(
    roots: Iterable[str | Path],
    *,
    project_dir: str | Path | None = None,
    include_external: bool = False,
    timeout: float = 30.0,
) -> list[Path]:

    raw_roots = list(roots)
    if not raw_roots:
        return []

    if project_dir is not None:
        project = Path(project_dir).resolve()
    else:
        project = find_lake_root(Path(raw_roots[0]).resolve())

    root_paths = [
        (Path(root) if Path(root).is_absolute() else project / Path(root)).resolve()
        for root in raw_roots
    ]
    deps_of: dict[Path, set[Path]] = {}
    seen: set[Path] = set()

    def crawl(path: Path) -> None:
        path = path.resolve()
        if path in seen:
            return
        seen.add(path)
        deps = set(
            lean_src_deps(
                path,
                project_dir=project,
                include_external=include_external,
                timeout=timeout,
            )
        )
        deps_of[path] = deps
        for dep in sorted(deps, key=lambda p: _sort_key(project, p)):
            crawl(dep)

    for root in root_paths:
        crawl(root)

    indegree: dict[Path, int] = {path: 0 for path in seen}
    children: dict[Path, set[Path]] = defaultdict(set)
    for path, deps in deps_of.items():
        for dep in deps:
            if dep not in indegree:
                continue
            children[dep].add(path)
            indegree[path] += 1

    ready = deque(
        sorted(
            (path for path, degree in indegree.items() if degree == 0),
            key=lambda p: _sort_key(project, p),
        )
    )
    ordered: list[Path] = []

    while ready:
        path = ready.popleft()
        ordered.append(path)
        for child in sorted(children[path], key=lambda p: _sort_key(project, p)):
            indegree[child] -= 1
            if indegree[child] == 0:
                ready.append(child)
        ready = deque(sorted(ready, key=lambda p: _sort_key(project, p)))

    if len(ordered) != len(seen):
        leftovers = sorted(
            (path for path, degree in indegree.items() if degree > 0),
            key=lambda p: _sort_key(project, p),
        )
        names = ", ".join(_sort_key(project, path) for path in leftovers[:5])
        suffix = "..." if len(leftovers) > 5 else ""
        raise LeanImportGraphError(f"cycle in Lean import graph near: {names}{suffix}")

    return ordered
