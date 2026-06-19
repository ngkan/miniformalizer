from __future__ import annotations

from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class MathlibSearch(MailboxAgent):


    def __init__(
        self,
        *,
        address: str,
        bus: MessageBus,
        max_concurrency: int = 2,
    ) -> None:
        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(MessageType.SEARCH_REQUEST.value,),
        )
        self.max_concurrency = max_concurrency

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
