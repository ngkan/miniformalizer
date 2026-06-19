from __future__ import annotations

import functools
import fnmatch
import itertools
import os
import subprocess
from pathlib import Path

from ..agent_sdk.tool import ToolList

_LS_MAX_ENTRIES = 30

def grep(pattern: str, directory: str = ".", file_glob: str = "", *, respect_git_ignore: bool = True) -> str:

    cmd = ["rg", "--line-number", "--heading", "-m", "50"]
    if not respect_git_ignore:
        cmd.append("--no-ignore")
    if ".lake" in Path(directory).parts:
        cmd.append("--follow")
    if file_glob:
        cmd += ["-g", file_glob]
    cmd += [pattern, directory]
    try:
        result = subprocess.run(cmd, capture_output=True, text=True)
        if result.returncode == 1:
            return "No matches found."
        if result.returncode > 1:
            return f"Error: {result.stderr.strip()}"
        output = result.stdout
        if len(output) > 12000:
            total_lines = output.count("\n")
            truncated = output[:12000]
            shown_lines = truncated.count("\n")
            output = (
                truncated
                + f"\n...[truncated at 12000 chars — {shown_lines} lines shown of {total_lines} total]"
            )
        return output or "No matches found."
    except FileNotFoundError:
        return "Error: `rg` (ripgrep) not found on PATH"

def glob(pattern: str, directory: str = ".", *, respect_git_ignore: bool = True) -> str:

    try:
        cmd = ["rg", "--files", "-g", pattern]
        if not respect_git_ignore:
            cmd.append("--no-ignore")
        cmd.append(directory)
        result = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
        )
        if result.returncode == 1 or not result.stdout.strip():
            return "No files matched."
        if result.returncode > 1:
            return f"Error: {result.stderr.strip()}"
        lines = result.stdout.strip().splitlines()
        if len(lines) > 500:
            lines = lines[:500] + [f"...[{len(lines) - 500} more files truncated]"]
        return "\n".join(lines)
    except FileNotFoundError:
        return "Error: `rg` (ripgrep) not found on PATH"

_READ_FILE_MAX_CHARS = 20_000

_READ_FILE_MAX_BYTES = 8 * 1024 * 1024

def read_file(path: str) -> str:

    p = Path(path)
    try:
        size = p.stat().st_size
    except Exception as e:
        return f"Error reading {path}: {e}"

    try:
        with p.open("r", errors="replace") as f:
            text = f.read(_READ_FILE_MAX_CHARS + 1)
    except Exception as e:
        return f"Error reading {path}: {e}"
    if len(text) > _READ_FILE_MAX_CHARS:
        text = text[:_READ_FILE_MAX_CHARS]
        hint = (
            f"\n...[truncated — {size} bytes on disk; showing first "
            f"{_READ_FILE_MAX_CHARS} chars; use read_lines_file to page]"
        )
        return text + hint
    return text

def read_lines_file(path: str, start: int = 1, end: int = -1) -> str:

    if start < 1:
        return f"Error: start must be >= 1 (got {start})"
    if end != -1 and end < start:
        return f"Error: end ({end}) must be >= start ({start}) or -1"

    _MAX_WINDOW_LINES = 500
    if end == -1:
        stop = start - 1 + _MAX_WINDOW_LINES
        capped_to_eof = True
    else:
        stop = end
        capped_to_eof = False

    try:
        with Path(path).open("r", errors="replace") as f:
            window = [
                line.rstrip("\n")
                for line in itertools.islice(f, start - 1, stop)
            ]
            overflow = capped_to_eof and next(f, None) is not None
    except Exception as e:
        return f"Error reading {path}: {e}"

    if not window:
        return f"Error: start ({start}) is beyond end of file"

    last = start - 1 + len(window)
    width = len(str(last))
    out = "\n".join(f"{i:>{width}}\t{line}" for i, line in enumerate(window, start))
    if overflow:
        out += f"\n...[truncated at {_MAX_WINDOW_LINES} lines; pass an explicit end or page from line {last + 1}]"
    return out

def write_file(path: str, content: str) -> str:

    try:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content)
        return f"Wrote {len(content)} bytes to {path}"
    except Exception as e:
        return f"Error writing {path}: {e}"

def edit_file(
    file_path: str,
    old_string: str,
    new_string: str,
    replace_all: bool = False,
) -> str:

    p = Path(file_path).expanduser()
    exists = p.exists()

    if old_string == "":
        if exists:
            return (
                f"Error: cannot create {file_path}: file already exists. "
                "Pass a non-empty old_string to edit it."
            )
        try:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(new_string)
        except OSError as e:
            return f"Error creating {file_path}: {e}"
        return f"Created file: {file_path} ({len(new_string)} bytes)"

    if not exists:
        return (
            f"Error: file not found: {file_path}. "
            "Use an empty old_string to create a new file."
        )

    try:
        content = p.read_text()
    except OSError as e:
        return f"Error reading {file_path}: {e}"

    occurrences = content.count(old_string)
    if occurrences == 0:
        return (
            f"Error: 0 occurrences of old_string found in {file_path}. "
            "No edits made — check whitespace, indentation, and surrounding context."
        )
    if occurrences > 1 and not replace_all:
        return (
            f"Error: found {occurrences} occurrences of old_string in {file_path} "
            "but replace_all is false. Add more surrounding context to make the "
            "match unique, or pass replace_all=True."
        )
    if old_string == new_string:
        return f"Error: old_string and new_string are identical; nothing to change in {file_path}."

    count = -1 if replace_all else 1
    new_content = content.replace(old_string, new_string, count)

    try:
        p.write_text(new_content)
    except OSError as e:
        return f"Error writing {file_path}: {e}"

    replacements = occurrences if replace_all else 1
    suffix = "replacement" if replacements == 1 else "replacements"
    return f"Successfully modified file: {file_path} ({replacements} {suffix})."

def insert_file(path: str, insert_line: int, insert_text: str) -> str:

    try:
        p = Path(path)
        content = p.read_text()
    except Exception as e:
        return f"Error reading {path}: {e}"

    lines = content.splitlines(keepends=True)
    total = len(lines)

    if insert_line < 0:
        return f"Error: insert_line must be >= 0 (got {insert_line})"
    if insert_line > total:
        return f"Error: insert_line ({insert_line}) is beyond end of file ({total} lines)"

    if not insert_text.endswith("\n"):
        insert_text = insert_text + "\n"

    lines.insert(insert_line, insert_text)

    try:
        p.write_text("".join(lines))
    except Exception as e:
        return f"Error writing {path}: {e}"

    return f"Inserted text after line {insert_line} in {path}"

def _git_ignored(directory: Path, names: list[str]) -> set[str]:

    if not names:
        return set()
    try:
        result = subprocess.run(
            ["git", "check-ignore", "--stdin", "-z"],
            input="\0".join(names),
            capture_output=True,
            text=True,
            cwd=str(directory),
        )
    except FileNotFoundError:
        return set()

    if result.returncode not in (0, 1):
        return set()
    return {n for n in result.stdout.split("\0") if n}

def list_directory(
    path: str,
    ignore: list[str] | None = None,
    respect_git_ignore: bool = True,
) -> str:

    p = Path(path).expanduser()
    try:
        p_resolved = p.resolve(strict=True)
    except FileNotFoundError:
        return f"Error: directory not found: {path}"
    except OSError as e:
        return f"Error: cannot access {path}: {e}"
    if not p_resolved.is_dir():
        return f"Error: path is not a directory: {path}"

    try:
        names = os.listdir(p_resolved)
    except OSError as e:
        return f"Error listing {path}: {e}"

    if not names:
        return f"Directory {p_resolved} is empty."

    git_ignored = _git_ignored(p_resolved, names) if respect_git_ignore else set()
    patterns = ignore or []

    entries: list[tuple[str, bool]] = []
    git_ignored_count = 0
    for name in names:
        if name in git_ignored:
            git_ignored_count += 1
            continue
        if any(fnmatch.fnmatch(name, pat) for pat in patterns):
            continue
        try:
            is_dir = (p_resolved / name).is_dir()
        except OSError:
            continue
        entries.append((name, is_dir))

    entries.sort(key=lambda e: (not e[1], e[0].lower()))

    total = len(entries)
    truncated = total > _LS_MAX_ENTRIES
    shown = entries[:_LS_MAX_ENTRIES] if truncated else entries
    body = "\n".join(f"{name}/" if is_dir else name for name, is_dir in shown)

    out = f"{p_resolved}:\n{body}"
    if truncated:
        omitted = total - _LS_MAX_ENTRIES
        term = "item" if omitted == 1 else "items"
        out += f"\n[{omitted} {term} truncated]"
    if git_ignored_count > 0:
        out += f"\n({git_ignored_count} git-ignored entries omitted)"
    return out

def file_tools(*, write: bool = True) -> ToolList:

    fns = [read_file, read_lines_file, grep, glob, list_directory]
    if write:
        fns += [write_file, edit_file, insert_file]
    return fns

def scoped_file_tools(
    base_dir: str | Path,
    *,
    write: bool = True,
    write_blocked_dirs: list[str] | None = None,
    write_allowed_list: list[str] | None = None,
    respect_git_ignore: bool = True,
) -> ToolList:

    base = str(Path(base_dir).resolve())
    _blocked = [str((Path(base) / d).resolve()) for d in (write_blocked_dirs or [])]
    _allowed = [str((Path(base) / d).resolve()) for d in (write_allowed_list or [])]

    def _resolve(path: str) -> str:
        return str(Path(base) / path)

    def _strip_base(result: str) -> str:

        return result.replace(base + "/", "")

    def _reject_absolute(path: str) -> str | None:
        if Path(path).is_absolute():
            return f"Error: absolute paths are not allowed; use a path relative to the project root (got: {path!r})"
        return None

    def _reject_traversal(path: str) -> str | None:
        target = (Path(base) / path).resolve()
        try:
            target.relative_to(base)
        except ValueError:
            return f"Error: path escapes the project root (got: {path!r})"
        return None

    def _reject_traversal_for_read(path: str) -> str | None:
        lexical_target = Path(os.path.abspath(os.path.normpath(Path(base) / path)))
        try:
            lexical_target.relative_to(Path(base) / ".lake")
            return None
        except ValueError:
            pass
        return _reject_traversal(path)

    def _reject_write_blocked(path: str) -> str | None:
        if not _blocked:
            return None
        target = (Path(base) / path).resolve()
        for blocked in _blocked:
            try:
                target.relative_to(blocked)
                rel = str(Path(blocked).relative_to(base))
                return f"Error: writes to {rel!r} are blocked (read-only directory)"
            except ValueError:
                pass
        return None

    def _reject_write_not_allowed(path: str) -> str | None:
        if not _allowed:
            return None
        target = (Path(base) / path).resolve()
        for allowed in _allowed:
            try:
                target.relative_to(allowed)
                return None
            except ValueError:
                pass
        allowed_rel = [str(Path(a).relative_to(base)) for a in _allowed]
        return f"Error: writes are only allowed under: {allowed_rel} (got: {path!r})"

    @functools.wraps(read_file)
    def _read_file(path: str) -> str:

        if err := _reject_absolute(path):
            return err
        if err := _reject_traversal_for_read(path):
            return err
        return _strip_base(read_file(_resolve(path)))

    def _grep(pattern: str, directory: str = "", file_glob: str = "") -> str:

        if directory and (err := _reject_absolute(directory)):
            return err
        if directory and (err := _reject_traversal_for_read(directory)):
            return err
        abs_dir = _resolve(directory) if directory else base
        result = grep(pattern, abs_dir, file_glob, respect_git_ignore=respect_git_ignore)
        if directory in ("", "."):
            lake_dir = Path(base) / ".lake"
            if lake_dir.exists():
                lake_result = grep(pattern, str(lake_dir), file_glob, respect_git_ignore=respect_git_ignore)
                if result == "No matches found.":
                    result = lake_result
                elif lake_result != "No matches found.":
                    result = result.rstrip() + "\n\n" + lake_result
        return result.replace(abs_dir + "/", (directory + "/") if directory else "")
    _grep.__name__ = "grep"

    def _glob(pattern: str, directory: str = "") -> str:

        if directory and (err := _reject_absolute(directory)):
            return err
        if directory and (err := _reject_traversal_for_read(directory)):
            return err
        abs_dir = _resolve(directory) if directory else base
        result = glob(pattern, abs_dir, respect_git_ignore=respect_git_ignore)
        return result.replace(abs_dir + "/", (directory + "/") if directory else "")
    _glob.__name__ = "glob"

    def _list_directory(
        path: str = "",
        ignore: list[str] | None = None,
    ) -> str:

        if path and (err := _reject_absolute(path)):
            return err
        if path and (err := _reject_traversal_for_read(path)):
            return err
        abs_path = _resolve(path) if path else base
        result = list_directory(abs_path, ignore, respect_git_ignore)
        return result.replace(
            abs_path, path or ".", 1
        )
    _list_directory.__name__ = "list_directory"

    @functools.wraps(read_lines_file)
    def _read_lines_file(path: str, start: int = 1, end: int = -1) -> str:

        if err := _reject_absolute(path):
            return err
        if err := _reject_traversal_for_read(path):
            return err
        return _strip_base(read_lines_file(_resolve(path), start, end))

    for _fn in (_grep, _glob, _list_directory):
        _fn.__annotations__ = {
            k: v
            for k, v in _fn.__annotations__.items()
            if k != "respect_git_ignore"
        }

    fns: list = [_read_lines_file, _read_file, _grep, _glob, _list_directory]

    if write:

        @functools.wraps(write_file)
        def _write_file(path: str, content: str) -> str:

            if err := _reject_absolute(path):
                return err
            if err := _reject_traversal(path):
                return err
            if err := _reject_write_not_allowed(path):
                return err
            if err := _reject_write_blocked(path):
                return err
            return _strip_base(write_file(_resolve(path), content))

        @functools.wraps(edit_file)
        def _edit_file(
            file_path: str,
            old_string: str,
            new_string: str,
            replace_all: bool = False,
        ) -> str:

            if err := _reject_absolute(file_path):
                return err
            if err := _reject_traversal(file_path):
                return err
            if err := _reject_write_not_allowed(file_path):
                return err
            if err := _reject_write_blocked(file_path):
                return err
            return _strip_base(
                edit_file(_resolve(file_path), old_string, new_string, replace_all)
            )

        @functools.wraps(insert_file)
        def _insert_file(path: str, insert_line: int, insert_text: str) -> str:

            if err := _reject_absolute(path):
                return err
            if err := _reject_traversal(path):
                return err
            if err := _reject_write_not_allowed(path):
                return err
            if err := _reject_write_blocked(path):
                return err
            return _strip_base(insert_file(_resolve(path), insert_line, insert_text))

        fns += [_write_file, _edit_file, _insert_file]

    return fns
