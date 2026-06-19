from __future__ import annotations

from pathlib import Path
from typing import Any

from .file_tools import (
    edit_file,
    glob,
    grep,
    insert_file,
    read_file,
    read_lines_file,
    write_file,
    list_directory,
    scoped_file_tools,
    file_tools,
)
from .lean_check import make_lean_check_tool
from .lean_pantograph import make_pantograph_semantic_tools
from .shell_tools import bash

ToolList = list[Any]

def search_tools() -> ToolList:

    return []

def prover_toolkit() -> ToolList:

    return [
        read_file,
        read_lines_file,
        grep,
        glob,
        edit_file,
        write_file,
        insert_file,
        bash,
    ] + search_tools()

def local_lean_toolkit(
    project_dir: str | Path | None = None,
    *,
    target_file: str | Path | None = None,
    pantograph_project_dir: str | Path | None = None,
    pantograph_pool: object | None = None,
    max_servers: int = 1,
) -> ToolList:

    return [
        *make_pantograph_semantic_tools(
            project_dir=project_dir,
            target_file=target_file,
            pantograph_project_dir=pantograph_project_dir,
            pantograph_pool=pantograph_pool,
            max_servers=max_servers,
        ),
    ]

def lean_check_toolkit(project_dir: str | Path | None = None) -> ToolList:

    return [make_lean_check_tool(project_dir=project_dir)]

def formalizer_toolkit() -> ToolList:

    return prover_toolkit()
