from __future__ import annotations

import abc
import asyncio
import uuid
from typing import Optional, Sequence

from ....agent_sdk.agent import BaseAgent as SdkAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

class MailboxAgent(abc.ABC):


    def __init__(
        self,
        *,
        address: str,
        bus: MessageBus,
        subscriptions: Sequence[str] = (),
        inner: Optional[SdkAgent] = None,
        poll_interval: float = 0.25,
    ) -> None:
        self.address = address
        self.bus = bus
        self.inner = inner
        self.poll_interval = poll_interval
        self._owner_id = f"{address}::{uuid.uuid4().hex[:6]}"
        self._stop = asyncio.Event()
        self.mailbox = bus.register(address)
        for topic in subscriptions:
            bus.subscribe(address, topic)

    @abc.abstractmethod
    async def handle(self, msg: Message) -> None:
        pass

    def emit(
        self,
        msg_type: MessageType,
        *,
        recipient: str,
        correlation_id: str,
        payload: dict,
        causation: Optional[Message] = None,
    ) -> None:

        self.bus.send(
            Message(
                type=msg_type.value,
                sender=self.address,
                recipient=recipient,
                correlation_id=correlation_id,
                payload=payload,
                reply_to=self.address,
                causation_id=causation.id if causation else None,
            )
        )

    async def run_forever(self) -> None:

        while not self._stop.is_set():
            msg = self.mailbox.claim(owner_id=self._owner_id)
            if msg is None:
                await asyncio.sleep(self.poll_interval)
                continue
            if msg.type == MessageType.SHUTDOWN.value:
                self.mailbox.ack(msg.id, owner_id=self._owner_id)
                self._stop.set()
                break
            try:
                await self.handle(msg)
            except Exception as exc:
                self.mailbox.nack(msg.id, owner_id=self._owner_id, error=str(exc))
            else:
                self.mailbox.ack(msg.id, owner_id=self._owner_id)

    def stop(self) -> None:
        self._stop.set()
