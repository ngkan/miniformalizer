from __future__ import annotations

from pathlib import Path
from typing import Optional

from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class VeriRefineGatekeeper(MailboxAgent):


    def __init__(
        self,
        *,
        address: str,
        bus: MessageBus,
        target_file: Path,
        verifier_address: str,
        progress_address: str,
    ) -> None:
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(
                MessageType.SKELETON_DRAFTED.value,
                MessageType.PATCH_PROPOSED.value,
                MessageType.PROOF_PATCH_PROPOSED.value,
                MessageType.VERIFY_RESULT.value,
            ),
        )
        self.target_file = target_file
        self.verifier_address = verifier_address
        self.progress_address = progress_address

        self._pending: dict[str, Message] = {}

    async def handle(self, msg: Message) -> None:
        if msg.type == MessageType.VERIFY_RESULT.value:
            await self._on_verify_result(msg)
        else:
            await self._on_patch_proposed(msg)

    async def _on_patch_proposed(self, msg: Message) -> None:

        raise NotImplementedError

    async def _on_verify_result(self, msg: Message) -> None:

        raise NotImplementedError
