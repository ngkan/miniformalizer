from __future__ import annotations

from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class Extractor(MailboxAgent):


    def __init__(self, *, address: str, bus: MessageBus, linker_address: str) -> None:
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(MessageType.DOCUMENT_RECEIVED.value,),
        )
        self.linker_address = linker_address

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
