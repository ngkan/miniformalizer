from __future__ import annotations

from pathlib import Path

from ...harnesses.m2f.agents.proof_planner import build_proof_planner
from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class ProofPlanner(MailboxAgent):


    def __init__(
        self,
        *,
        address: str,
        bus: MessageBus,
        writer_topic: str,
        project_path: Path,
        model: str | None = None,
    ) -> None:
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(
                MessageType.STATEMENT_COMPILED.value,
                MessageType.PATCH_REJECTED.value,
            ),
            inner=build_proof_planner(model, project_path=project_path),
        )
        self.writer_topic = writer_topic

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
