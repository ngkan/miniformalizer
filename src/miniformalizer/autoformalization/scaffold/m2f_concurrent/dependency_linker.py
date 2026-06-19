from __future__ import annotations

from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class DependencyLinker(MailboxAgent):


    def __init__(self, *, address: str, bus: MessageBus, skeleton_topic: str) -> None:
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(MessageType.BLOCK_EXTRACTED.value,),
        )
        self.skeleton_topic = skeleton_topic

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
