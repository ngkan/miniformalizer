from __future__ import annotations

import json
import threading
from pathlib import Path

import pytest

from miniformalizer.tasks.file_locks import (
    acquire_file_lock,
    describe_lock,
    list_file_locks,
    release_all_file_locks,
    release_file_lock,
)

@pytest.fixture
def project(tmp_path: Path) -> Path:

    (tmp_path / ".miniformalizer").mkdir()
    (tmp_path / ".miniformalizer" / "project.yaml").write_text("name: test\n")
    return tmp_path

def _lock_file(project: Path) -> Path:
    return project / ".miniformalizer" / "worker-pool-state" / "file_locks.json"

class TestAcquire:
    def test_acquire_creates_lock_file(self, project: Path) -> None:
        target = project / "Foo.lean"
        res = acquire_file_lock(
            str(target), owner_id="agent-1", project_root=project
        )
        assert res["success"]
        assert res["owner_id"] == "agent-1"
        assert _lock_file(project).is_file()
        payload = json.loads(_lock_file(project).read_text())
        assert str(target.resolve()) in payload["locks"]

    def test_second_owner_is_rejected(self, project: Path) -> None:
        target = project / "Foo.lean"
        acquire_file_lock(str(target), owner_id="agent-1", project_root=project)
        res = acquire_file_lock(
            str(target), owner_id="agent-2", project_root=project
        )
        assert not res["success"]
        assert "agent-1" in res["error"]
        assert res["lock"]["owner_id"] == "agent-1"

    def test_same_owner_refreshes(self, project: Path) -> None:
        target = project / "Foo.lean"
        first = acquire_file_lock(
            str(target), owner_id="agent-1", project_root=project
        )
        second = acquire_file_lock(
            str(target), owner_id="agent-1", project_root=project
        )
        assert first["success"] and second["success"]

        entry = describe_lock(str(target), project_root=project)
        assert entry["owner_id"] == "agent-1"

    def test_force_steals_lock(self, project: Path) -> None:
        target = project / "Foo.lean"
        acquire_file_lock(str(target), owner_id="agent-1", project_root=project)
        res = acquire_file_lock(
            str(target), owner_id="agent-2", force=True, project_root=project
        )
        assert res["success"]
        assert describe_lock(str(target), project_root=project)["owner_id"] == "agent-2"

    def test_empty_path_rejected(self, project: Path) -> None:
        res = acquire_file_lock("", owner_id="agent-1", project_root=project)
        assert not res["success"]
        assert "path" in res["error"]

    def test_empty_owner_rejected(self, project: Path) -> None:
        res = acquire_file_lock(
            str(project / "Foo.lean"), owner_id="", project_root=project
        )
        assert not res["success"]
        assert "owner_id" in res["error"]

    def test_paths_are_resolved(self, project: Path) -> None:

        target = project / "Foo.lean"
        target.touch()
        res = acquire_file_lock(
            str(target), owner_id="agent-1", project_root=project
        )
        assert Path(res["path"]).is_absolute()

class TestRelease:
    def test_owner_can_release(self, project: Path) -> None:
        target = project / "Foo.lean"
        acquire_file_lock(str(target), owner_id="agent-1", project_root=project)
        res = release_file_lock(
            str(target), owner_id="agent-1", project_root=project
        )
        assert res["success"] and res["released"]
        assert describe_lock(str(target), project_root=project) == {}

    def test_non_owner_cannot_release(self, project: Path) -> None:
        target = project / "Foo.lean"
        acquire_file_lock(str(target), owner_id="agent-1", project_root=project)
        res = release_file_lock(
            str(target), owner_id="agent-2", project_root=project
        )
        assert not res["success"]
        assert describe_lock(str(target), project_root=project)["owner_id"] == "agent-1"

    def test_release_unheld_is_noop(self, project: Path) -> None:
        res = release_file_lock(
            str(project / "Never.lean"), owner_id="agent-1", project_root=project
        )
        assert res["success"]
        assert not res["released"]

    def test_force_release_any_owner(self, project: Path) -> None:
        target = project / "Foo.lean"
        acquire_file_lock(str(target), owner_id="agent-1", project_root=project)
        res = release_file_lock(
            str(target), owner_id="intruder", force=True, project_root=project
        )
        assert res["success"] and res["released"]

    def test_release_all_for_owner(self, project: Path) -> None:
        for name in ("A.lean", "B.lean", "C.lean"):
            acquire_file_lock(
                str(project / name), owner_id="agent-1", project_root=project
            )
        acquire_file_lock(
            str(project / "Other.lean"), owner_id="agent-2", project_root=project
        )
        res = release_all_file_locks(owner_id="agent-1", project_root=project)
        assert res["success"]
        assert res["count"] == 3
        remaining = list_file_locks(project_root=project)
        assert len(remaining) == 1
        assert remaining[0]["owner_id"] == "agent-2"

    def test_release_all_requires_owner(self, project: Path) -> None:
        res = release_all_file_locks(owner_id="", project_root=project)
        assert not res["success"]

class TestExpiry:
    def test_expired_lock_is_cleaned_on_read(self, project: Path) -> None:
        target = project / "Foo.lean"
        acquire_file_lock(
            str(target), owner_id="agent-1", ttl_seconds=60, project_root=project
        )

        path = _lock_file(project)
        payload = json.loads(path.read_text())
        key = str(target.resolve())
        payload["locks"][key]["expires_at"] = "2000-01-01T00:00:00+00:00"
        path.write_text(json.dumps(payload))

        assert list_file_locks(project_root=project) == []

        res = acquire_file_lock(
            str(target), owner_id="agent-2", project_root=project
        )
        assert res["success"]

    def test_ttl_is_floored_to_60s(self, project: Path) -> None:
        target = project / "Foo.lean"
        res = acquire_file_lock(
            str(target), owner_id="agent-1", ttl_seconds=1, project_root=project
        )

        assert res["success"]
        assert len(list_file_locks(project_root=project)) == 1

class TestThreadSafety:
    def test_only_one_thread_wins_the_lock(self, project: Path) -> None:
        target = project / "Hot.lean"
        winners: list[str] = []
        barrier = threading.Barrier(8)

        def worker(tag: str) -> None:
            barrier.wait()
            res = acquire_file_lock(
                str(target), owner_id=tag, project_root=project
            )
            if res["success"]:
                winners.append(tag)

        threads = [
            threading.Thread(target=worker, args=(f"agent-{i}",))
            for i in range(8)
        ]
        for t in threads:
            t.start()
        for t in threads:
            t.join()

        assert len(winners) == 1
        locks = list_file_locks(project_root=project)
        assert len(locks) == 1
        assert locks[0]["owner_id"] == winners[0]

class TestIntrospection:
    def test_describe_returns_empty_for_missing(self, project: Path) -> None:
        assert describe_lock(str(project / "Missing.lean"), project_root=project) == {}

    def test_list_returns_sorted(self, project: Path) -> None:
        for name in ("Zeta.lean", "Alpha.lean", "Mu.lean"):
            acquire_file_lock(
                str(project / name), owner_id="agent-1", project_root=project
            )
        locks = list_file_locks(project_root=project)
        paths = [lock["path"] for lock in locks]
        assert paths == sorted(paths)
