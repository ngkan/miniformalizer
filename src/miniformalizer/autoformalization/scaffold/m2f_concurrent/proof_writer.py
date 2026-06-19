from __future__ import annotations

from pathlib import Path

from ...harnesses.m2f.agents.proof_writer import build_proof_writer
from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class ProofWriter(MailboxAgent):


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
            subscriptions=(MessageType.PROOF_PLAN_READY.value,),
            inner=build_proof_writer(model, project_path=project_path),
        )
        self.gatekeeper_for = gatekeeper_for

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
