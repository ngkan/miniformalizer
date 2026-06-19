from __future__ import annotations

import json
import math
import random
import sqlite3
import time
from dataclasses import dataclass, field
from pathlib import Path

def _compiled_to_int(compiled: bool | None) -> int | None:

    return None if compiled is None else int(bool(compiled))

def _int_to_compiled(value: int | None) -> bool | None:

    return None if value is None else bool(value)

@dataclass
class SketchRecord:


    id: str
    sketch_path: str
    elo: float = 1200.0
    lambda_mean: float = 1.0
    visit_count: int = 0
    generation: int = 0
    parent_id: str | None = None
    solved: bool = False

    compiled: bool | None = True
    metadata: dict = field(default_factory=dict)

    def to_dict(self) -> dict:
        return {
            "id": self.id,
            "sketch_path": self.sketch_path,
            "elo": self.elo,
            "lambda_mean": self.lambda_mean,
            "visit_count": self.visit_count,
            "generation": self.generation,
            "parent_id": self.parent_id,
            "solved": self.solved,
            "compiled": self.compiled,
            "metadata": self.metadata,
        }

    @classmethod
    def from_dict(cls, d: dict) -> SketchRecord:
        return cls(
            id=d["id"],
            sketch_path=d["sketch_path"],
            elo=d.get("elo", 1200.0),
            lambda_mean=d.get("lambda_mean", 1.0),
            visit_count=d.get("visit_count", 0),
            generation=d.get("generation", 0),
            parent_id=d.get("parent_id"),
            solved=d.get("solved", False),
            compiled=d.get("compiled", True),
            metadata=d.get("metadata", {}),
        )

    @classmethod
    def _from_row(cls, row: sqlite3.Row) -> SketchRecord:
        return cls(
            id=row["id"],
            sketch_path=row["sketch_path"],
            elo=row["elo"],
            lambda_mean=row["lambda_mean"],
            visit_count=row["visit_count"],
            generation=row["generation"],
            parent_id=row["parent_id"],
            solved=bool(row["solved"]),
            compiled=_int_to_compiled(row["compiled"]),
            metadata=json.loads(row["metadata"]) if row["metadata"] else {},
        )

_SCHEMA = """\
CREATE TABLE IF NOT EXISTS sketches (
    id          TEXT PRIMARY KEY,
    sketch_path TEXT NOT NULL,
    elo         REAL NOT NULL DEFAULT 1200.0,
    lambda_mean REAL NOT NULL DEFAULT 1.0,
    visit_count INTEGER NOT NULL DEFAULT 0,
    generation  INTEGER NOT NULL DEFAULT 0,
    parent_id   TEXT,
    solved      INTEGER NOT NULL DEFAULT 0,
    compiled    INTEGER DEFAULT 1,
    metadata    TEXT NOT NULL DEFAULT '{}'
);
CREATE TABLE IF NOT EXISTS meta (
    key   TEXT PRIMARY KEY,
    value TEXT NOT NULL
);
"""

_SCHEMA_INDEX = """\
CREATE INDEX IF NOT EXISTS idx_selectable_elo
    ON sketches (solved, compiled, elo DESC);
"""

class Population:


    def __init__(self, storage_path: Path, pop_size: int = 64) -> None:
        self.storage_path = Path(storage_path)
        self.pop_size = pop_size
        self.storage_path.parent.mkdir(parents=True, exist_ok=True)
        self._db = sqlite3.connect(str(self.storage_path), isolation_level=None)
        self._db.row_factory = sqlite3.Row
        self._db.execute("PRAGMA journal_mode=WAL")
        self._db.execute("PRAGMA synchronous=NORMAL")
        self._db.executescript(_SCHEMA)

        cols = {r["name"] for r in self._db.execute("PRAGMA table_info(sketches)")}
        if "compiled" not in cols:
            self._db.execute(
                "ALTER TABLE sketches ADD COLUMN compiled INTEGER DEFAULT 1"
            )
        self._db.executescript(_SCHEMA_INDEX)
        row = self._db.execute(
            "SELECT value FROM meta WHERE key='id_counter'"
        ).fetchone()
        self._id_counter: int = int(row["value"]) if row else 0

    def close(self) -> None:
        self._db.close()

    def add(
        self,
        sketch_path: Path,
        parent_id: str | None = None,
        *,
        generation: int = 0,
        compiled: bool | None = True,
        metadata: dict | None = None,
    ) -> SketchRecord:

        self._id_counter += 1
        rid = f"s{self._id_counter:04d}"
        meta_json = json.dumps(metadata) if metadata else "{}"

        self._db.execute(
            "INSERT OR REPLACE INTO meta (key, value) VALUES ('id_counter', ?)",
            (str(self._id_counter),),
        )
        self._db.execute(
            "INSERT INTO sketches (id, sketch_path, elo, lambda_mean, visit_count, "
            "generation, parent_id, solved, compiled, metadata) "
            "VALUES (?,?,?,?,?,?,?,?,?,?)",
            (rid, str(sketch_path), 1200.0, 1.0, 0, generation, parent_id, 0,
             _compiled_to_int(compiled), meta_json),
        )
        return SketchRecord(
            id=rid,
            sketch_path=str(sketch_path),
            parent_id=parent_id,
            generation=generation,
            compiled=compiled,
            metadata=metadata or {},
        )

    def remove(self, record_id: str) -> None:
        self._db.execute("DELETE FROM sketches WHERE id=?", (record_id,))

    def update_elo(self, record_id: str, new_elo: float, lambda_mean: float) -> None:
        self._db.execute(
            "UPDATE sketches SET elo=?, lambda_mean=? WHERE id=?",
            (new_elo, lambda_mean, record_id),
        )

    def increment_visit(self, record_id: str) -> None:
        self._db.execute(
            "UPDATE sketches SET visit_count = visit_count + 1 WHERE id=?",
            (record_id,),
        )

    def mark_solved(self, record_id: str) -> None:
        self._db.execute(
            "UPDATE sketches SET solved=1 WHERE id=?", (record_id,)
        )

    def get(self, record_id: str) -> SketchRecord | None:
        row = self._db.execute(
            "SELECT * FROM sketches WHERE id=?", (record_id,)
        ).fetchone()
        return SketchRecord._from_row(row) if row else None

    def list_active(self) -> list[SketchRecord]:

        rows = self._db.execute(
            "SELECT * FROM sketches WHERE solved=0 AND compiled=1 ORDER BY elo DESC"
        ).fetchall()
        return [SketchRecord._from_row(r) for r in rows]

    def list_all(self) -> list[SketchRecord]:

        rows = self._db.execute(
            "SELECT * FROM sketches ORDER BY elo DESC"
        ).fetchall()
        return [SketchRecord._from_row(r) for r in rows]

    def top_k(self, k: int = 64) -> list[SketchRecord]:

        rows = self._db.execute(
            "SELECT * FROM sketches WHERE solved=0 AND compiled=1 "
            "ORDER BY elo DESC LIMIT ?",
            (k,),
        ).fetchall()
        return [SketchRecord._from_row(r) for r in rows]

    def __len__(self) -> int:
        row = self._db.execute("SELECT COUNT(*) AS n FROM sketches").fetchone()
        return row["n"]

    def __contains__(self, record_id: str) -> bool:
        row = self._db.execute(
            "SELECT 1 FROM sketches WHERE id=?", (record_id,)
        ).fetchone()
        return row is not None

    def save(self) -> None:
        pass

    async def save_async(self) -> None:
        pass

    def load(self) -> None:
        pass

    def snapshot_elo_stats(
        self,
        out_path: str | Path,
        *,
        generation: int | None = None,
        tag: str | None = None,
    ) -> int:

        out = Path(out_path)
        out.parent.mkdir(parents=True, exist_ok=True)
        snapshot_ts = time.time()
        rows = self._db.execute(
            "SELECT id, elo, lambda_mean, visit_count, generation, solved, compiled "
            "FROM sketches ORDER BY elo DESC"
        ).fetchall()
        with out.open("a") as f:
            for r in rows:
                f.write(
                    json.dumps(
                        {
                            "snapshot": snapshot_ts,
                            "generation": generation,
                            "tag": tag,
                            "id": r["id"],
                            "elo": r["elo"],
                            "lambda_mean": r["lambda_mean"],
                            "visit_count": r["visit_count"],
                            "record_generation": r["generation"],
                            "solved": bool(r["solved"]),
                            "compiled": _int_to_compiled(r["compiled"]),
                        }
                    )
                    + "\n"
                )
        return len(rows)

    def cull(self, hard_limit: int = 5_000) -> int:

        row = self._db.execute(
            "SELECT COUNT(*) AS n FROM sketches WHERE solved=0 AND compiled=1"
        ).fetchone()
        active_count = row["n"]
        if active_count <= hard_limit:
            return 0

        self._db.execute(
            "DELETE FROM sketches WHERE solved=0 AND compiled=1 AND id NOT IN "
            "(SELECT id FROM sketches WHERE solved=0 AND compiled=1 "
            "ORDER BY elo DESC LIMIT ?)",
            (hard_limit,),
        )
        return active_count - hard_limit

def _log_prior(theta: float) -> float:

    exp_theta = math.exp(theta)
    return theta - 2.0 * math.log1p(exp_theta)

def _log_likelihood(thetas: dict[str, float], rankings: list[list[str]]) -> float:

    ll = 0.0
    for ranking in rankings:
        for i in range(len(ranking) - 1):
            sid = ranking[i]
            if sid not in thetas:
                continue
            ll += thetas[sid]
            tail_thetas = [
                thetas[rj] for rj in ranking[i:] if rj in thetas
            ]
            if not tail_thetas:
                continue
            max_theta = max(tail_thetas)
            denom = max_theta + math.log(
                sum(math.exp(t - max_theta) for t in tail_thetas)
            )
            ll -= denom
    return ll

def _log_posterior(thetas: dict[str, float], rankings: list[list[str]]) -> float:
    lp = sum(_log_prior(t) for t in thetas.values())
    lp += _log_likelihood(thetas, rankings)
    return lp

def compute_elo_from_rankings(
    rankings: list[list[str]],
    active_records: list[SketchRecord] | None = None,
    *,
    n_iter: int = 1000,
    n_burnin: int = 200,
    thin: int = 25,
    seed: int | None = None,
) -> dict[str, tuple[float, float]]:

    rng = random.Random(seed)

    all_ids: set[str] = set()
    for r in rankings:
        all_ids.update(r)

    thetas: dict[str, float] = {}
    if active_records:
        rec_map = {r.id: r for r in active_records}
        for sid in all_ids:
            rec = rec_map.get(sid)
            thetas[sid] = math.log(rec.lambda_mean) if rec and rec.lambda_mean > 0 else 0.0
    for sid in all_ids:
        if sid not in thetas:
            thetas[sid] = 0.0

    if not thetas:
        return {}

    sketch_ids = sorted(thetas.keys())
    samples: dict[str, list[float]] = {sid: [] for sid in sketch_ids}
    prop_sigma = 0.1
    accepted = 0
    total_proposals = 0
    adapt_every = 50

    total_iters = n_burnin + n_iter
    for it in range(total_iters):
        for sid in sketch_ids:
            old_theta = thetas[sid]
            current_lp = _log_posterior(thetas, rankings)

            new_theta = old_theta + rng.gauss(0.0, prop_sigma)
            thetas[sid] = new_theta
            proposed_lp = _log_posterior(thetas, rankings)

            total_proposals += 1
            if math.log(rng.random()) < proposed_lp - current_lp:
                accepted += 1
            else:
                thetas[sid] = old_theta

        if it < n_burnin and it > 0 and it % adapt_every == 0:
            acc_rate = accepted / max(total_proposals, 1)
            if acc_rate < 0.15:
                prop_sigma *= 0.8
            elif acc_rate > 0.35:
                prop_sigma *= 1.2
            prop_sigma = max(0.01, min(prop_sigma, 2.0))
            accepted = 0
            total_proposals = 0

        if it >= n_burnin and (it - n_burnin) % thin == 0:
            for sid in sketch_ids:
                samples[sid].append(math.exp(thetas[sid]))

    result: dict[str, tuple[float, float]] = {}
    for sid in sketch_ids:
        lambdas = samples[sid]
        if not lambdas:
            result[sid] = (1200.0, 1.0)
            continue
        lambda_mean = sum(lambdas) / len(lambdas)
        if lambda_mean <= 0:
            result[sid] = (1200.0, 1.0)
            continue
        elo = 1200.0 + 400.0 * math.log10(lambda_mean)
        result[sid] = (elo, lambda_mean)

    return result

def thompson_select(
    population: Population,
    *,
    k: int = 7,
    top_n: int = 64,
    rng: random.Random | None = None,
) -> list[SketchRecord]:

    if rng is None:
        rng = random.Random()

    candidates = population.top_k(top_n)
    if len(candidates) <= k:
        return list(candidates)

    sigma = 0.5
    scored: list[tuple[float, SketchRecord]] = []
    for r in candidates:
        mu = math.log(max(r.lambda_mean, 1e-6))
        sampled = math.exp(rng.gauss(mu, sigma))
        scored.append((sampled, r))

    scored.sort(key=lambda x: x[0], reverse=True)

    seen: set[str] = set()
    result: list[SketchRecord] = []
    for _, r in scored:
        if r.id not in seen:
            seen.add(r.id)
            result.append(r)
        if len(result) >= k:
            break
    if len(result) < k:
        remaining = [r for r in candidates if r.id not in seen]
        remaining.sort(key=lambda r: r.visit_count)
        for r in remaining:
            result.append(r)
            if len(result) >= k:
                break
    return result

def p_ucb_select(
    population: Population,
    *,
    c: float = 0.2,
    top_n: int = 64,
    rng: random.Random | None = None,
) -> SketchRecord | None:

    if rng is None:
        rng = random.Random()

    candidates = population.top_k(top_n)
    if not candidates:
        return None

    elos = [r.elo for r in candidates]
    min_elo = min(elos)
    max_elo = max(elos)
    elo_range = max_elo - min_elo

    if elo_range > 0:
        q_vals = [(r.elo - min_elo) / elo_range for r in candidates]
    else:
        q_vals = [0.5 for _ in candidates]

    total_visits = sum(r.visit_count for r in candidates)
    sqrt_total = math.sqrt(max(total_visits, 1))

    best_score = -float("inf")
    best: list[SketchRecord] = []
    for r, q in zip(candidates, q_vals):
        score = q + c * sqrt_total / (r.visit_count + 1)
        if score > best_score:
            best_score = score
            best = [r]
        elif math.isclose(score, best_score, rel_tol=1e-12):
            best.append(r)

    chosen = rng.choice(best)
    population.increment_visit(chosen.id)
    return chosen

def seed_population(
    population: Population,
    source_sketch: Path,
) -> SketchRecord:

    out_dir = population.storage_path.parent
    out_dir.mkdir(parents=True, exist_ok=True)
    copy_path = out_dir / f"gen000_s0001.lean"
    copy_path.write_text(source_sketch.read_text())
    return population.add(copy_path, generation=0)
