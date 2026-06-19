from __future__ import annotations

import uuid
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from enum import Enum
from typing import Any, Optional

def _utc_now_iso() -> str:
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()

def new_message_id() -> str:
    return f"msg-{uuid.uuid4().hex[:10]}"

class MessageType(str, Enum):


    DOCUMENT_RECEIVED = "document_received"
    BLOCK_EXTRACTED = "block_extracted"
    BLOCK_ORDERED = "block_ordered"

    SKELETON_DRAFTED = "skeleton_drafted"
    STATEMENT_COMPILED = "statement_compiled"

    AUDIT_PASSED = "audit_passed"
    AUDIT_FLAGGED = "audit_flagged"

    PROOF_PLAN_READY = "proof_plan_ready"
    PROOF_PATCH_PROPOSED = "proof_patch_proposed"

    PATCH_PROPOSED = "patch_proposed"
    VERIFY_REQUEST = "verify_request"
    VERIFY_RESULT = "verify_result"
    PATCH_COMMITTED = "patch_committed"
    PATCH_REJECTED = "patch_rejected"
    VERIFY_FAILED = "verify_failed"

    SEARCH_REQUEST = "search_request"
    SEARCH_RESULT = "search_result"

    BUDGET_EXCEEDED = "budget_exceeded"
    UNIT_DONE = "unit_done"
    UNIT_FAILED = "unit_failed"
    SHUTDOWN = "shutdown"

@dataclass
class Message:


    type: str
    sender: str
    recipient: str
    correlation_id: str
    payload: dict[str, Any] = field(default_factory=dict)
    id: str = field(default_factory=new_message_id)
    reply_to: Optional[str] = None
    causation_id: Optional[str] = None

    status: str = "pending"
    owner_id: Optional[str] = None
    attempts: int = 0
    created_at: str = field(default_factory=_utc_now_iso)
    updated_at: str = field(default_factory=_utc_now_iso)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, d: dict[str, Any]) -> "Message":
        return cls(**{k: d[k] for k in d if k in cls.__dataclass_fields__})
