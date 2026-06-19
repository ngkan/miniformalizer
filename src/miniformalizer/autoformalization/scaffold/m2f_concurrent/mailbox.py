from __future__ import annotations

import json
import threading
import uuid
from pathlib import Path
from typing import Optional

from .messages import Message

STATE_DIRNAME = ".miniformalizer"
SCAFFOLD_STATE_DIRNAME = "m2f-concurrent-state"
MAILBOX_DIRNAME = "mailboxes"

def _state_root(project_root: Optional[Path]) -> Path:
    base = (project_root or Path.cwd()).resolve()
    return base / STATE_DIRNAME / SCAFFOLD_STATE_DIRNAME

class Mailbox:


    _MAX_ATTEMPTS = 3

    def __init__(self, address: str, project_root: Optional[Path] = None) -> None:
        self.address = address
        self.path = _state_root(project_root) / MAILBOX_DIRNAME / f"{address}.json"
        self._lock = threading.Lock()
        self._items: dict[str, Message] = {}
        self._order: list[str] = []
        self.load()

    def load(self) -> None:

        raise NotImplementedError

    def _snapshot_locked(self) -> None:

        raise NotImplementedError

    def deliver(self, msg: Message) -> None:

        raise NotImplementedError

    def claim(self, *, owner_id: str) -> Optional[Message]:

        raise NotImplementedError

    def ack(self, msg_id: str, *, owner_id: str) -> bool:

        raise NotImplementedError

    def nack(self, msg_id: str, *, owner_id: str, error: str = "") -> bool:

        raise NotImplementedError

    def pending_count(self) -> int:
        raise NotImplementedError

    def drained(self) -> bool:

        raise NotImplementedError

class MessageBus:


    def __init__(self, project_root: Optional[Path] = None) -> None:
        self.project_root = project_root
        self._mailboxes: dict[str, Mailbox] = {}
        self._subscribers: dict[str, list[str]] = {}
        self._lock = threading.Lock()

    def register(self, address: str) -> Mailbox:

        raise NotImplementedError

    def subscribe(self, address: str, topic: str) -> None:

        raise NotImplementedError

    def send(self, msg: Message) -> None:

        raise NotImplementedError

    def mailbox(self, address: str) -> Mailbox:
        raise NotImplementedError

    def all_drained(self) -> bool:

        raise NotImplementedError
