from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from ...common.lean_diagnostics import (
    Diagnostic,
    Range,
    count_errors,
    count_sorry,
    verify_file,
)

_HEADER_KEYWORDS = {"import", "open", "namespace", "section", "prelude", "set_option"}

def header_region(text: str) -> Range:

    lines = text.splitlines()
    last = -1
    for i, line in enumerate(lines):
        stripped = line.strip()
        if not stripped or stripped.startswith("--") or stripped.startswith("/-"):
            continue
        tok = stripped.split(None, 1)[0] if stripped.split(None, 1) else ""
        if tok in _HEADER_KEYWORDS:
            last = i
        else:
            break
    if last == -1:
        return Range(0, 0, 0, 0)
    return Range(0, 0, last + 1, 0)

def localize(diagnostics: list[Diagnostic], scope: Range) -> list[Diagnostic]:

    return [d for d in diagnostics if d.range.intersects(scope)]

def expand_scope(scope: Range, diagnostics: list[Diagnostic]) -> Range:

    expanded = scope
    for d in diagnostics:
        expanded = expanded.union(d.range)
    return expanded

def count_errors_in_scope(diagnostics: list[Diagnostic], scope: Range) -> int:

    return count_errors(localize(diagnostics, scope))

def stage1_improved(
    old_errors: int,
    old_local_errors: int,
    new_errors: int,
    new_local_errors: int,
) -> bool:

    return (new_errors < old_errors) or (
        new_errors == old_errors and new_local_errors < old_local_errors
    )

def stage2_improved(
    old_errors: int,
    old_holes: int,
    new_errors: int,
    new_holes: int,
) -> bool:

    return (new_errors < old_errors) or (
        new_errors == old_errors and new_holes < old_holes
    )

@dataclass
class PatchResult:
    accepted: bool
    diagnostics: list[Diagnostic]

def _snapshot(path: Path) -> str:
    return path.read_text(encoding="utf-8")

def _restore(path: Path, content: str) -> None:
    path.write_text(content, encoding="utf-8")

def _apply_patch(path: Path, scope: Range, new_text: str) -> None:

    lines = path.read_text(encoding="utf-8").splitlines()
    before = lines[: scope.start_line]
    after = lines[scope.end_line :]
    new_lines = new_text.splitlines()
    result = "\n".join(before + new_lines + after)
    path.write_text(result, encoding="utf-8")

async def try_patch_stage1(
    file_path: str | Path,
    scope: Range,
    patch: str,
    old_diagnostics: list[Diagnostic],
    *,
    project_dir: str | Path | None = None,
    timeout: float = 120.0,
) -> PatchResult:

    file_path = Path(file_path)
    saved = _snapshot(file_path)

    old_errors = count_errors(old_diagnostics)
    old_local = count_errors_in_scope(old_diagnostics, scope)

    _apply_patch(file_path, scope, patch)
    ok, new_diags = await verify_file(
        file_path, project_dir=project_dir, timeout=timeout
    )
    new_errors = count_errors(new_diags)
    new_local = count_errors_in_scope(new_diags, scope)

    if stage1_improved(old_errors, old_local, new_errors, new_local):
        return PatchResult(accepted=True, diagnostics=new_diags)

    _restore(file_path, saved)
    return PatchResult(accepted=False, diagnostics=old_diagnostics)

async def try_patch_stage2(
    file_path: str | Path,
    scope: Range,
    patch: str,
    old_diagnostics: list[Diagnostic],
    *,
    project_dir: str | Path | None = None,
    timeout: float = 120.0,
) -> PatchResult:

    file_path = Path(file_path)
    saved = _snapshot(file_path)

    old_errors = count_errors(old_diagnostics)
    old_holes = count_sorry(saved)

    _apply_patch(file_path, scope, patch)
    ok, new_diags = await verify_file(
        file_path, project_dir=project_dir, timeout=timeout
    )
    new_text = file_path.read_text(encoding="utf-8")
    new_errors = count_errors(new_diags)
    new_holes = count_sorry(new_text)

    if stage2_improved(old_errors, old_holes, new_errors, new_holes):
        return PatchResult(accepted=True, diagnostics=new_diags)

    _restore(file_path, saved)
    return PatchResult(accepted=False, diagnostics=old_diagnostics)
