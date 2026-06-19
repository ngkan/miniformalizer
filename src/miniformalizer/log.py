from __future__ import annotations

import os
import sys
from pathlib import Path

from loguru import logger

_ENV_LOG_DIR = "MINIFORMALIZER_LOG_DIR"
_ENV_LOG_LEVEL = "MINIFORMALIZER_LOG_LEVEL"
_DEFAULT_DIR = ".miniformalizer/logs"
_DEFAULT_LEVEL = "DEBUG"
_FILE_FMT = (
    "{time:YYYY-MM-DD HH:mm:ss.SSS} | {level:8} | {name}:{function}:{line} | {message}"
)
_STDERR_FMT = (
    "<green>{time:HH:mm:ss.SSS}</green> "
    "<level>{level:<7}</level> "
    "<cyan>{name}</cyan> "
    "<dim>|</dim> "
    "{message}"
)

_setup_done = False

def _stderr_format(record: dict) -> str:

    base = _STDERR_FMT
    if record["level"].no < logger.level("WARNING").no:
        base = f"<dim>{base}</dim>"
    return base + "\n"

def setup_logging(
    log_dir: str | Path | None = None,
    file_level: str | None = None,
) -> None:

    global _setup_done
    if _setup_done:
        return
    _setup_done = True

    logger.remove()
    logger.add(sys.stderr, level="INFO", format=_stderr_format)

    resolved = Path(os.environ.get(_ENV_LOG_DIR, log_dir or _DEFAULT_DIR))
    resolved.mkdir(parents=True, exist_ok=True)
    level = file_level or os.environ.get(_ENV_LOG_LEVEL, _DEFAULT_LEVEL)

    logger.add(
        resolved / "agent.log",
        level=level,
        format=_FILE_FMT,
        rotation="10 MB",
        retention="7 days",
        enqueue=True,
    )
    logger.debug("loguru file sink initialized: {}", resolved / "agent.log")
