from __future__ import annotations

from pathlib import Path

from .base import MailboxAgent
from .mailbox import MessageBus
from .messages import Message, MessageType

AUDITOR_INSTRUCTION = """\
You are a Lean 4 statement-faithfulness auditor. Given an informal mathematical
claim (with its source excerpt) and a *compiling* Lean declaration, judge whether
the Lean statement faithfully captures the informal one. Check: quantifier order
and scope, every hypothesis present, the conclusion matches, and implicit
assumptions are made explicit. Output a verdict (PASS / FLAG) and, on FLAG, a
concrete list of discrepancies for the SkeletonGenerator to address.
"""

class FaithfulnessAuditor(MailboxAgent):


    def __init__(
        self,
        *,
        address: str,
        bus: MessageBus,
        skeleton_topic: str,
        progress_address: str,
        project_path: Path,
        model: str | None = None,
    ) -> None:

        super().__init__(
            address=address,
            bus=bus,
            subscriptions=(MessageType.STATEMENT_COMPILED.value,),
        )
        self.skeleton_topic = skeleton_topic
        self.progress_address = progress_address

    async def handle(self, msg: Message) -> None:

        raise NotImplementedError
