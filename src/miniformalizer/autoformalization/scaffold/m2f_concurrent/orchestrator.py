from __future__ import annotations

from pathlib import Path
from typing import Iterable

from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class Orchestrator(MailboxAgent):


    def __init__(
        self,
        *,
        address: str,
        bus: MessageBus,
        extractor_address: str,
        skeleton_topic: str,
        max_repairs: int = 10,
        max_replans: int = 21,
        max_verifier_calls: int | None = None,
    ) -> None:
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(
                MessageType.BLOCK_ORDERED.value,
                MessageType.STATEMENT_COMPILED.value,
                MessageType.UNIT_DONE.value,
                MessageType.UNIT_FAILED.value,
                MessageType.VERIFY_RESULT.value,
            ),
        )
        self.extractor_address = extractor_address
        self.skeleton_topic = skeleton_topic
        self.max_repairs = max_repairs
        self.max_replans = max_replans
        self.max_verifier_calls = max_verifier_calls

        self._units: dict[str, dict] = {}
        self._verifier_calls = 0

    def seed(self, document_paths: Iterable[Path]) -> None:

        raise NotImplementedError

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
