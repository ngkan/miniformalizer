from __future__ import annotations

from pathlib import Path

from ...harnesses.m2f.agents.error_fixer import build_error_fixer
from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class ProofErrorFixer(MailboxAgent):


    def __init__(
        self,
        *,
        address: str,
        bus: MessageBus,
        gatekeeper_for,
        project_path: Path,
        model: str | None = None,
    ) -> None:
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(MessageType.VERIFY_FAILED.value,),
            inner=build_error_fixer(model, project_path=project_path),
        )
        self.gatekeeper_for = gatekeeper_for

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
