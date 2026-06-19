from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

from .stage1.compiler import Stage1Config, Stage1Result
from .stage2.repair import Stage2Config, Stage2Result

@dataclass
class M2FConfig:

    stage1: Stage1Config = field(default_factory=Stage1Config)
    stage2: Stage2Config | None = None
    output_dir: Path = Path("formalization")
    log_dir: Path | None = None
    project_name: str | None = None
    resume: bool = True
    skip_stage1: bool = False

    def __post_init__(self) -> None:

        self.output_dir = Path(self.output_dir).resolve()
        if self.log_dir is None:
            self.log_dir = self.output_dir / ".m2f_logs"
        else:
            self.log_dir = Path(self.log_dir).resolve()

    @property
    def project_dir(self) -> Path:

        return self.output_dir / (self.project_name or "LeanProject")

@dataclass
class M2FResult:

    stage1: Stage1Result
    stage2: Stage2Result | None
    project_path: Path
    run_id: str
    metrics_path: Path
    history_path: Path

    @property
    def total_verifier_calls(self) -> int:
        s2 = self.stage2
        return self.stage1.total_verifier_calls + (s2.total_verifier_calls if s2 else 0)

    @property
    def total_oracle_calls(self) -> int:
        s2 = self.stage2
        return self.stage1.total_oracle_calls + (s2.total_oracle_calls if s2 else 0)
