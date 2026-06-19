from __future__ import annotations

import math
from pathlib import Path

import pytest

from miniformalizer.autoformalization.harnesses.nexus.population import (
    Population,
    SketchRecord,
    compute_elo_from_rankings,
    p_ucb_select,
    seed_population,
)

def test_sketch_record_defaults():
    r = SketchRecord(id="s1", sketch_path="/tmp/test.lean")
    assert r.elo == 1200.0
    assert r.lambda_mean == 1.0
    assert r.visit_count == 0
    assert r.generation == 0
    assert r.parent_id is None
    assert r.solved is False

def test_sketch_record_roundtrip():
    r = SketchRecord(
        id="s42",
        sketch_path="/tmp/s42.lean",
        elo=1350.0,
        lambda_mean=2.5,
        visit_count=3,
        generation=5,
        parent_id="s01",
        solved=True,
        metadata={"foo": "bar"},
    )
    d = r.to_dict()
    r2 = SketchRecord.from_dict(d)
    assert r2.id == r.id
    assert r2.elo == r.elo
    assert r2.lambda_mean == r.lambda_mean
    assert r2.visit_count == r.visit_count
    assert r2.generation == r.generation
    assert r2.parent_id == r.parent_id
    assert r2.solved == r.solved
    assert r2.metadata == r.metadata

def test_population_add_and_get(tmp_path: Path):
    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    rec = pop.add(src)
    assert rec.id.startswith("s")
    assert pop.get(rec.id) is not None
    assert pop.get(rec.id).elo == 1200.0

def test_population_remove(tmp_path: Path):
    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    r1 = pop.add(src)
    r2 = pop.add(src)
    assert len(pop) == 2
    pop.remove(r1.id)
    assert len(pop) == 1
    assert pop.get(r1.id) is None
    assert pop.get(r2.id) is not None

def test_population_list_active_excludes_solved(tmp_path: Path):
    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    r1 = pop.add(src)
    r2 = pop.add(src)
    pop.mark_solved(r1.id)
    active = pop.list_active()
    assert len(active) == 1
    assert active[0].id == r2.id

def test_population_top_k(tmp_path: Path):
    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    ids = []
    for i in range(5):
        r = pop.add(src)
        pop.update_elo(r.id, 1200.0 + i * 10, 1.0)
        ids.append(r.id)
    top = pop.top_k(3)
    assert len(top) == 3

    assert top[0].id == ids[-1]

def test_population_persistence(tmp_path: Path):
    pop_path = tmp_path / "pop.json"
    pop = Population(pop_path)
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    pop.add(src)
    pop.save()

    pop2 = Population(pop_path)
    pop2.load()
    assert len(pop2) == 1
    assert pop2.list_all()[0].id == pop.list_all()[0].id

def test_population_cull(tmp_path: Path):
    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    for i in range(10):
        r = pop.add(src)
        pop.update_elo(r.id, 1200.0 + i, 1.0)
    assert len(pop) == 10

    assert pop.cull(hard_limit=100) == 0
    assert len(pop) == 10
    removed = pop.cull(hard_limit=3)
    assert removed == 7
    assert len(pop) == 3

    assert pop.list_all()[0].elo == 1209.0

def test_population_increment_visit(tmp_path: Path):
    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    r = pop.add(src)
    assert r.visit_count == 0
    pop.increment_visit(r.id)
    assert pop.get(r.id).visit_count == 1

def test_elo_winner_gets_higher_rating():

    rankings = [["s1", "s2", "s3"]]
    updates = compute_elo_from_rankings(rankings, n_iter=500, n_burnin=100, seed=42)
    assert updates["s1"][0] > updates["s2"][0]
    assert updates["s2"][0] > updates["s3"][0]

def test_elo_consistent_winner():

    rankings = [
        ["s1", "s2", "s3"],
        ["s1", "s3", "s2"],
        ["s1", "s2", "s4"],
    ]
    updates = compute_elo_from_rankings(rankings, n_iter=500, n_burnin=100, seed=42)
    assert updates["s1"][0] > 1300

def test_elo_preserves_existing_lambda(tmp_path: Path):

    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    r1 = pop.add(src)
    r2 = pop.add(src)
    pop.update_elo(r1.id, 1500.0, 5.0)
    pop.update_elo(r2.id, 900.0, 0.2)

    rankings = [["s1", "s2"]]

    rankings[0] = [r1.id, r2.id]
    updates = compute_elo_from_rankings(rankings, pop.list_active(), n_iter=500, n_burnin=100, seed=42)

    assert updates[r1.id][0] > 1000
    assert updates[r2.id][0] > 900

def test_elo_no_rankings():

    updates = compute_elo_from_rankings([])
    assert updates == {}

def test_p_ucb_selects_highest_elo_first(tmp_path: Path):
    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    r_low = pop.add(src)
    r_high = pop.add(src)
    pop.update_elo(r_low.id, 1000.0, 0.5)
    pop.update_elo(r_high.id, 1400.0, 3.0)

    chosen = p_ucb_select(pop, c=0.0)
    assert chosen is not None
    assert chosen.id == r_high.id

def test_p_ucb_explores_with_visits(tmp_path: Path):

    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "test.lean"
    src.write_text("sorry")
    r_explored = pop.add(src)
    r_unexplored = pop.add(src)
    pop.update_elo(r_explored.id, 1300.0, 2.0)
    pop.update_elo(r_unexplored.id, 1290.0, 1.5)
    for _ in range(5):
        pop.increment_visit(r_explored.id)

    chosen = p_ucb_select(pop, c=2.0, top_n=10)
    assert chosen is not None
    assert chosen.id == r_unexplored.id

def test_p_ucb_empty_population(tmp_path: Path):
    pop = Population(tmp_path / "pop.json")
    assert p_ucb_select(pop) is None

def test_seed_population(tmp_path: Path):
    pop = Population(tmp_path / "pop.json")
    src = tmp_path / "source.lean"
    src.write_text("-- EVOLVE-BLOCK-START\nsorry\n-- EVOLVE-BLOCK-END\n")

    rec = seed_population(pop, src)
    assert len(pop) == 1
    assert rec.elo == 1200.0
    assert rec.generation == 0
    assert Path(rec.sketch_path).exists()
    assert Path(rec.sketch_path).read_text() == src.read_text()
