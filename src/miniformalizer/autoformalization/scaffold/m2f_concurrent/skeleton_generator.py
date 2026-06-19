from __future__ import annotations

from pathlib import Path

from ....agent_sdk.agent import Agent
from ...harnesses.m2f.agents.skeleton_generator import build_skeleton_generator
from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class SkeletonGenerator(MailboxAgent):


    def __init__(
        self,
        *,
        address: str,
        bus: MessageBus,
        gatekeeper_for,
        project_path: Path,
        model: str | None = None,
    ) -> None:
        inner: Agent = build_skeleton_generator(model, project_path=project_path)
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(
                MessageType.BLOCK_ORDERED.value,
                MessageType.AUDIT_FLAGGED.value,
                MessageType.PATCH_REJECTED.value,
            ),
            inner=inner,
        )
        self.gatekeeper_for = gatekeeper_for

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
