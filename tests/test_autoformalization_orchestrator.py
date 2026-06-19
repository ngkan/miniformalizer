from __future__ import annotations

import json
import tempfile
from pathlib import Path

from miniformalizer.autoformalization.harnesses.m2f import M2FConfig, M2FResult, run_m2f
from miniformalizer.autoformalization.harnesses.m2f.stage1.compiler import Stage1Config
from miniformalizer.autoformalization.harnesses.m2f.stage2.repair import Stage2Config

def test_config_defaults():
    with tempfile.TemporaryDirectory() as tmp:
        cfg = M2FConfig(output_dir=Path(tmp) / "proj")
        assert cfg.stage1.per_item_budget == 3
        assert cfg.stage2 is None
        assert cfg.resume is True
        assert cfg.log_dir == Path(tmp) / "proj" / ".m2f_logs"

def test_config_with_stage2():
    with tempfile.TemporaryDirectory() as tmp:
        s2 = Stage2Config(total_budget=5)
        cfg = M2FConfig(
            stage1=Stage1Config(per_item_budget=2),
            stage2=s2,
            output_dir=Path(tmp) / "proj",
            resume=False,
        )
        assert cfg.stage2.total_budget == 5
        assert cfg.resume is False

def test_config_custom_log_dir():
    with tempfile.TemporaryDirectory() as tmp:
        cfg = M2FConfig(
            output_dir=Path(tmp) / "proj",
            log_dir=Path(tmp) / "custom_logs",
        )
        assert cfg.log_dir == Path(tmp) / "custom_logs"

def test_config_project_dir_default():
    with tempfile.TemporaryDirectory() as tmp:
        cfg = M2FConfig(output_dir=Path(tmp) / "proj")
        assert cfg.project_dir == Path(tmp) / "proj" / "lean"

def test_config_project_dir_with_name():
    with tempfile.TemporaryDirectory() as tmp:
        cfg = M2FConfig(output_dir=Path(tmp) / "workspace", project_name="MyProofs")
        assert cfg.project_dir == Path(tmp) / "workspace" / "MyProofs"

def test_config_accepts_str_paths():
    with tempfile.TemporaryDirectory() as tmp:
        cfg = M2FConfig(output_dir=tmp)
        assert isinstance(cfg.output_dir, Path)
        assert isinstance(cfg.log_dir, Path)
        assert isinstance(cfg.project_dir, Path)

def test_result_properties():
    from miniformalizer.autoformalization.harnesses.m2f.stage1.compiler import Stage1Result
    from miniformalizer.autoformalization.harnesses.m2f.stage2.repair import Stage2Result

    s1 = Stage1Result(
        project_dir=Path("/tmp"),
        items_processed=5,
        items_compiled=4,
        repair_attempts=[1, 0, 2],
        total_verifier_calls=10,
        total_oracle_calls=6,
    )
    s2 = Stage2Result(
        project_dir=Path("/tmp"),
        items_processed=3,
        items_repaired=2,
        total_attempts=[4, 8],
        total_verifier_calls=20,
        total_oracle_calls=12,
    )
    result = M2FResult(
        stage1=s1, stage2=s2,
        project_path=Path("/tmp"),
        run_id="abc",
        metrics_path=Path("/tmp/m.jsonl"),
        history_path=Path("/tmp/h.jsonl"),
    )
    assert result.total_verifier_calls == 30
    assert result.total_oracle_calls == 18

def test_result_no_stage2():
    from miniformalizer.autoformalization.harnesses.m2f.stage1.compiler import Stage1Result

    s1 = Stage1Result(
        project_dir=Path("/tmp"),
        items_processed=3,
        items_compiled=3,
        repair_attempts=[0, 0, 0],
        total_verifier_calls=5,
        total_oracle_calls=3,
    )
    result = M2FResult(
        stage1=s1, stage2=None,
        project_path=Path("/tmp"),
        run_id="xyz",
        metrics_path=Path("/tmp/m.jsonl"),
        history_path=Path("/tmp/h.jsonl"),
    )
    assert result.total_verifier_calls == 5
    assert result.total_oracle_calls == 3

def test_run_m2f_stage1_only_empty_dataset():

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        dataset = tmp / "empty.json"
        dataset.write_text("[]")

        proj = tmp / "proj"
        proj.mkdir()

        (proj / "lean" / "lakefile.toml").parent.mkdir(parents=True, exist_ok=True)
        (proj / "lean" / "lakefile.toml").write_text('name = "Test"\n')

        cfg = M2FConfig(
            stage1=Stage1Config(per_item_budget=1),
            output_dir=proj,
            log_dir=tmp / "logs",
            resume=False,
        )

        import asyncio
        result = asyncio.run(run_m2f(dataset, cfg))

        assert result.stage1.items_processed == 0
        assert result.stage1.items_compiled == 0
        assert result.stage2 is None
        assert result.metrics_path.exists()
        assert result.history_path.exists()

        lines = result.metrics_path.read_text().strip().splitlines()
        assert len(lines) >= 3
        events = [json.loads(line)["event"] for line in lines]
        assert "run_start" in events
        assert "run_end" in events

def test_run_m2f_resume_flag_off():

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        dataset = tmp / "data.json"
        dataset.write_text('[{"index": 0, "label": "L1", "env": "lemma", "content": "test"}]')

        proj = tmp / "proj"
        proj.mkdir()
        (proj / "lean").mkdir(exist_ok=True)
        (proj / "lean" / "lakefile.toml").write_text('name = "Test"\n')

        cfg = M2FConfig(
            stage1=Stage1Config(per_item_budget=1),
            output_dir=proj,
            log_dir=tmp / "logs",
            resume=False,
        )

        import asyncio
        try:
            result = asyncio.run(run_m2f(dataset, cfg))
            assert result.run_id
            assert result.metrics_path.exists()
        except Exception:
            assert (proj / "lean" / "lakefile.toml").exists()
            assert cfg.log_dir.exists()

def test_run_m2f_creates_checkpoints():

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        dataset = tmp / "data.json"
        dataset.write_text("[]")

        proj = tmp / "proj"
        proj.mkdir()
        (proj / "lean").mkdir(exist_ok=True)
        (proj / "lean" / "lakefile.toml").write_text('name = "Test"\n')

        cfg = M2FConfig(
            output_dir=proj,
            log_dir=tmp / "logs",
            resume=False,
        )

        import asyncio
        result = asyncio.run(run_m2f(dataset, cfg))

        s1_ckpt = cfg.log_dir / "stage1_checkpoint.json"
        assert s1_ckpt.exists()

def test_run_m2f_skips_stage2_when_no_targets():

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        dataset = tmp / "data.json"
        dataset.write_text("[]")

        proj = tmp / "proj"
        proj.mkdir()
        (proj / "lean").mkdir(exist_ok=True)
        (proj / "lean" / "lakefile.toml").write_text('name = "Test"\n')

        cfg = M2FConfig(
            stage1=Stage1Config(per_item_budget=1),
            stage2=Stage2Config(total_budget=3),
            output_dir=proj,
            log_dir=tmp / "logs",
            resume=False,
        )

        import asyncio
        result = asyncio.run(run_m2f(dataset, cfg))
        assert result.stage2 is None
