from __future__ import annotations

import threading
from pathlib import Path

import pytest

from miniformalizer.tasks.work_queue import WorkQueue

@pytest.fixture
def project(tmp_path: Path) -> Path:
    (tmp_path / ".miniformalizer").mkdir()
    (tmp_path / ".miniformalizer" / "project.yaml").write_text("name: test\n")
    return tmp_path

class TestEnqueue:
    def test_enqueue_single(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        item = q.enqueue("thm.one", payload={"file": "A.lean"})
        assert item.target == "thm.one"
        assert item.status == "pending"
        assert item.payload == {"file": "A.lean"}
        assert item.id.startswith("wi-")
        assert len(q.list()) == 1

    def test_enqueue_many_preserves_order(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        items = q.enqueue_many(["a", "b", "c", "d"])
        assert [i.target for i in q.list()] == ["a", "b", "c", "d"]
        assert [i.id for i in items] == [i.id for i in q.list()]

    def test_enqueue_persists_to_disk(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue("x")
        q.enqueue("y")

        fresh = WorkQueue(project_root=project)
        assert [i.target for i in fresh.list()] == ["x", "y"]
        assert all(i.status == "pending" for i in fresh.list())

class TestClaim:
    def test_claim_returns_first_pending(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue_many(["a", "b", "c"])
        item = q.claim(owner_id="agent-1")
        assert item is not None
        assert item.target == "a"
        assert item.status == "in_progress"
        assert item.owner_id == "agent-1"
        assert item.attempts == 1

    def test_claim_returns_none_when_empty(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        assert q.claim(owner_id="agent-1") is None

    def test_claim_skips_in_progress(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue_many(["a", "b"])
        first = q.claim(owner_id="agent-1")
        second = q.claim(owner_id="agent-2")
        assert first.target == "a" and second.target == "b"
        assert q.claim(owner_id="agent-3") is None

    def test_claim_requires_owner_id(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue("a")
        with pytest.raises(ValueError):
            q.claim(owner_id="")

class TestCompleteFailRequeue:
    def test_complete_by_owner(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue("a")
        item = q.claim(owner_id="agent-1")
        assert q.complete(item.id, owner_id="agent-1") is True
        assert q.list(status="done")[0].id == item.id

    def test_complete_rejects_wrong_owner(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue("a")
        item = q.claim(owner_id="agent-1")
        assert q.complete(item.id, owner_id="agent-2") is False
        assert q.list(status="in_progress")[0].id == item.id

    def test_fail_requeues_below_max_attempts(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue("a")
        item = q.claim(owner_id="agent-1")
        assert q.fail(item.id, owner_id="agent-1", error="oops") is True

        refreshed = q.list()[0]
        assert refreshed.status == "pending"
        assert refreshed.owner_id is None
        assert refreshed.last_error == "oops"

    def test_fail_marks_failed_after_max_attempts(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue("a")
        for _ in range(3):
            item = q.claim(owner_id="agent-1")
            assert item is not None
            q.fail(item.id, owner_id="agent-1", error="nope")
        assert q.list(status="failed")[0].attempts == 3
        assert q.claim(owner_id="agent-1") is None

    def test_requeue_does_not_consume_attempt(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue("a")
        for _ in range(5):
            item = q.claim(owner_id="agent-1")
            assert item is not None, "requeue must not exhaust retries"
            assert q.requeue(item.id, owner_id="agent-1") is True

        assert q.list()[0].status == "pending"
        assert q.list()[0].attempts == 0

    def test_requeue_rejects_wrong_owner(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue("a")
        item = q.claim(owner_id="agent-1")
        assert q.requeue(item.id, owner_id="agent-2") is False

class TestAggregates:
    def test_counts_reflect_statuses(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue_many(["a", "b", "c", "d"])
        done = q.claim(owner_id="agent-1")
        q.complete(done.id, owner_id="agent-1")
        running = q.claim(owner_id="agent-2")
        c = q.counts()
        assert c["done"] == 1
        assert c["in_progress"] == 1
        assert c["pending"] == 2
        assert c["failed"] == 0
        assert running is not None

    def test_drained_when_all_terminal(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        assert q.drained() is True
        q.enqueue_many(["a", "b"])
        assert q.drained() is False
        for _ in range(2):
            item = q.claim(owner_id="agent-1")
            q.complete(item.id, owner_id="agent-1")
        assert q.drained() is True

    def test_drained_counts_failed_as_terminal(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue("a")

        for _ in range(3):
            item = q.claim(owner_id="agent-1")
            q.fail(item.id, owner_id="agent-1")
        assert q.drained() is True

class TestClaimContention:
    def test_each_item_claimed_exactly_once(self, project: Path) -> None:
        q = WorkQueue(project_root=project)
        q.enqueue_many([f"t-{i}" for i in range(20)])
        claimed_ids: list[str] = []
        claimed_lock = threading.Lock()

        def worker(tag: str) -> None:
            while True:
                item = q.claim(owner_id=tag)
                if item is None:
                    return
                with claimed_lock:
                    claimed_ids.append(item.id)
                q.complete(item.id, owner_id=tag)

        threads = [threading.Thread(target=worker, args=(f"a-{i}",)) for i in range(6)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()

        assert len(claimed_ids) == 20
        assert len(set(claimed_ids)) == 20
        assert q.counts()["done"] == 20
