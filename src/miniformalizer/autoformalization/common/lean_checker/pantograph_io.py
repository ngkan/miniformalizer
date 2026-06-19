from __future__ import annotations

import re
from pathlib import Path
from typing import Iterable

_IMPORT_RE = re.compile(
    r"^\s*(?:public\s+)?(?:meta\s+)?import(?:\s+all)?\s+([\w.]+)\s*$"
)

_MODULE_MARKER_RE = re.compile(r"^\s*module\s*$")

def split_lean_header(src: str) -> tuple[list[str], str]:

    lines = src.splitlines()
    imports: list[str] = []
    body_lines = list(lines)
    in_block_comment = False
    for i, line in enumerate(lines):
        stripped = line.strip()
        if in_block_comment:
            if "-/" in line:
                in_block_comment = False
            continue
        if stripped == "" or stripped.startswith("--"):
            continue
        if stripped.startswith("/-"):

            if "-/" not in stripped[2:]:
                in_block_comment = True
            continue
        m = _IMPORT_RE.match(line)
        if m:
            imports.append(m.group(1))
            body_lines[i] = ""
            continue
        if _MODULE_MARKER_RE.match(line):
            body_lines[i] = ""
            continue

        break
    body = "\n".join(body_lines)
    if src.endswith("\n"):
        body += "\n"
    return imports, body

async def create_server_for_source(
    project_dir: str | Path,
    src: str,
    **kwargs,
) -> object:

    from pantograph import Server

    imports = imports_for_source(src)
    return await Server.create(project_path=str(project_dir), imports=imports, **kwargs)

_AUTOIMPLICIT_OFF = (
    "set_option autoImplicit false\nset_option relaxedAutoImplicit false\n"
)
AUTOIMPLICIT_OFF_LINES = _AUTOIMPLICIT_OFF.count("\n")

def with_autoimplicit_off(body: str) -> str:

    return _AUTOIMPLICIT_OFF + body

def imports_for_source(src: str) -> list[str]:

    imports, _ = split_lean_header(src)
    return imports or ["Init"]

def _message_severity(message: object) -> str:

    sev = getattr(message, "severity", None)
    if sev is None and isinstance(message, dict):
        sev = message.get("severity")
    if isinstance(sev, str):
        return sev.lower()
    name = getattr(sev, "name", None)
    if isinstance(name, str):
        return name.lower()
    if sev == 1:
        return "error"
    if sev == 2:
        return "warning"
    if sev == 3:
        return "info"
    return str(sev).lower() if sev is not None else "info"

def _message_text(message: object) -> str:
    for attr in ("data", "message", "text"):
        value = getattr(message, attr, None)
        if value:
            return str(value).strip()
    if isinstance(message, dict):
        for key in ("data", "message", "text"):
            value = message.get(key)
            if value:
                return str(value).strip()
    return str(message).strip()

def compile_units_ok(units: Iterable[object]) -> tuple[bool, list[str]]:

    errors: list[str] = []
    for unit in units or []:
        messages = getattr(unit, "messages", None)
        if messages is None and isinstance(unit, dict):
            messages = unit.get("messages")
        for m in messages or []:
            if _message_severity(m) == "error":
                errors.append(_message_text(m))
    return (not errors, errors)

async def verify_source_via_pool(
    pool: object, source: str
) -> tuple[bool, list[str]] | None:

    _, body = split_lean_header(source)
    async with pool.lease() as server:
        if server is None:
            return None
        units = await server.check_compile_async(
            body, read_header=False
        )
    return compile_units_ok(list(units or []))
