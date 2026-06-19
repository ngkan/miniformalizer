from __future__ import annotations

import json
from pathlib import Path

from miniformalizer.agent_sdk.session import Session, ToolContext

def test_append_accumulates_messages() -> None:
    s = Session()
    assert s.messages == []
    s.append({"role": "user", "content": "hi"})
    s.append({"role": "assistant", "content": "hello"})
    assert [m["role"] for m in s.messages] == ["user", "assistant"]

def test_to_from_jsonl_round_trips_messages(tmp_path: Path) -> None:
    s = Session(messages=[
        {"role": "user", "content": "q"},
        {"role": "assistant", "content": "a", "tool_calls": [{"id": "x"}]},
    ])

    path = tmp_path / "nested" / "session.jsonl"
    s.to_jsonl(path)
    assert path.exists()

    loaded = Session.from_jsonl(path)
    assert loaded.messages == s.messages

def test_to_jsonl_serializes_non_native_values(tmp_path: Path) -> None:

    s = Session(messages=[{"role": "user", "content": Path("/tmp/x")}])
    path = tmp_path / "s.jsonl"
    s.to_jsonl(path)
    loaded = Session.from_jsonl(path)
    assert loaded.messages[0]["content"] == "/tmp/x"

def test_from_jsonl_tolerates_blank_lines(tmp_path: Path) -> None:
    path = tmp_path / "s.jsonl"
    path.write_text(
        json.dumps({"role": "user", "content": "a"}) + "\n"
        "\n"
        + json.dumps({"role": "assistant", "content": "b"}) + "\n"
    )
    loaded = Session.from_jsonl(path)
    assert [m["content"] for m in loaded.messages] == ["a", "b"]

def test_from_jsonl_restores_session_state(tmp_path: Path) -> None:
    path = tmp_path / "s.jsonl"
    path.write_text(
        json.dumps({"role": "user", "content": "a"}) + "\n"
        + json.dumps({"_session_state": {"counter": 7, "flag": True}}) + "\n"
    )
    loaded = Session.from_jsonl(path)
    assert loaded.messages == [{"role": "user", "content": "a"}]
    assert loaded.state == {"counter": 7, "flag": True}

def test_from_jsonl_missing_file_is_empty(tmp_path: Path) -> None:
    loaded = Session.from_jsonl(tmp_path / "does_not_exist.jsonl")
    assert loaded.messages == []
    assert loaded.state == {}

def test_tool_context_delegates_to_session() -> None:
    s = Session(state={"k": 1}, trace_id="trace-1", span_id="span-1")
    ctx = ToolContext(session=s)

    assert ctx.state is s.state
    assert ctx.trace_id == "trace-1"
    assert ctx.span_id == "span-1"
    assert ctx.escalate is False

    ctx.state["k"] = 2
    assert s.state["k"] == 2

    ctx.escalate = True
    assert ctx.escalate is True

if __name__ == "__main__":
    import tempfile

    test_append_accumulates_messages()
    for fn in (
        test_to_from_jsonl_round_trips_messages,
        test_to_jsonl_serializes_non_native_values,
        test_from_jsonl_tolerates_blank_lines,
        test_from_jsonl_restores_session_state,
        test_from_jsonl_missing_file_is_empty,
    ):
        with tempfile.TemporaryDirectory() as d:
            fn(Path(d))
    test_tool_context_delegates_to_session()
    print("ok")
