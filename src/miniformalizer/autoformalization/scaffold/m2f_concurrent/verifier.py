from __future__ import annotations

from pathlib import Path
from typing import Optional

from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class Verifier(MailboxAgent):


    def __init__(
        self,
        *,
        address: str,
        bus: MessageBus,
        project_dir: Path,
        progress_address: str,
        max_concurrency: int = 4,
    ) -> None:
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(MessageType.VERIFY_REQUEST.value,),
        )
        self.project_dir = project_dir
        self.progress_address = progress_address
        self.max_concurrency = max_concurrency

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
