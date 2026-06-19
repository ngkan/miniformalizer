from __future__ import annotations

import uuid
from datetime import datetime, timezone

def ts_slug(label: str = "") -> str:
    suffix = f"-{label}" if label else ""
    return datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S") + suffix + "-" + uuid.uuid4().hex[:6]
