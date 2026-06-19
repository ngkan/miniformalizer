from __future__ import annotations

from pathlib import Path

from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class ProgressKeeper(MailboxAgent):


    def __init__(self, *, address: str, bus: MessageBus, log_dir: Path, run_id: str) -> None:
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(
                MessageType.PATCH_COMMITTED.value,
                MessageType.STATEMENT_COMPILED.value,
                MessageType.AUDIT_PASSED.value,
                MessageType.AUDIT_FLAGGED.value,
                MessageType.VERIFY_RESULT.value,
                MessageType.UNIT_DONE.value,
                MessageType.UNIT_FAILED.value,
            ),
        )
        self.log_dir = log_dir
        self.run_id = run_id

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
