from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from .lean_diagnostics import count_errors, count_sorry, verify_file
from .lean_integrity import check_lean_integrity

@dataclass(frozen=True)
class FileVerification:


    ok: bool
    n_errors: int
    remaining_sorry: int
    error: str | None = None

def snapshot_file(path: str | Path) -> str:

    return Path(path).read_text(encoding="utf-8")

def restore_file(path: str | Path, text: str) -> None:

    Path(path).write_text(text, encoding="utf-8")

async def verify_compilable(
    path: str | Path,
    *,
    project_dir: str | Path,
    timeout: float = 120.0,
) -> FileVerification:

    path = Path(path)
    ok, diagnostics = await verify_file(path, project_dir=project_dir, timeout=timeout)
    n_errors = count_errors(diagnostics)
    messages = [d.message for d in diagnostics if d.severity == "error"]
    if not messages:
        messages = [d.message for d in diagnostics]
    detail = "; ".join(m for m in messages[:3] if m)
    if len(messages) > 3:
        detail = f"{detail}; ..."
    error = None if ok else f"Lean verification failed{f': {detail}' if detail else ''}"
    return FileVerification(
        ok=ok,
        n_errors=n_errors,
        remaining_sorry=count_sorry(path.read_text(encoding="utf-8")),
        error=error,
    )

def integrity_error(before_text: str, after_text: str) -> str | None:

    return check_lean_integrity(before_text, after_text).error
