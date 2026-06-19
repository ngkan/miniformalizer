from __future__ import annotations

from dataclasses import dataclass

BLOCK_START = "-- EVOLVE-BLOCK-START"
BLOCK_END = "-- EVOLVE-BLOCK-END"
VALUE_START = "-- EVOLVE-VALUE-START"
VALUE_END = "-- EVOLVE-VALUE-END"

@dataclass(frozen=True)
class Region:
    kind: str
    start: int
    end: int

class MarkerError(ValueError):
    pass

def parse_regions(text: str) -> list[Region]:

    pairs = (
        ("block", BLOCK_START, BLOCK_END),
        ("value", VALUE_START, VALUE_END),
    )
    events: list[tuple[int, str, str]] = []
    for kind, start, end in pairs:
        for off in _find_all(text, start):
            events.append((off, kind, "start"))
        for off in _find_all(text, end):
            events.append((off, kind, "end"))
    events.sort(key=lambda x: x[0])

    regions: list[Region] = []
    open_kind: str | None = None
    open_offset: int | None = None
    for off, kind, side in events:
        if side == "start":
            if open_kind is not None:
                raise MarkerError(
                    f"nested or unclosed marker at offset {off}: still inside {open_kind}"
                )
            open_kind = kind
            tag = BLOCK_START if kind == "block" else VALUE_START

            nl = text.find("\n", off + len(tag))
            open_offset = (nl + 1) if nl != -1 else off + len(tag)
        else:
            if open_kind != kind:
                raise MarkerError(
                    f"marker mismatch at offset {off}: expected {open_kind} end, got {kind} end"
                )
            assert open_offset is not None

            line_start = text.rfind("\n", 0, off)
            body_end = (line_start + 1) if line_start != -1 else off
            if body_end > open_offset:
                regions.append(Region(kind=kind, start=open_offset, end=body_end))
            else:
                regions.append(Region(kind=kind, start=open_offset, end=open_offset))
            open_kind = None
            open_offset = None

    if open_kind is not None:
        raise MarkerError(f"unclosed marker: {open_kind}")
    if not regions:
        raise MarkerError(
            "no EVOLVE-BLOCK or EVOLVE-VALUE regions found; sketch is not editable"
        )
    return regions

def assert_edit_in_region(text: str, old: str, new: str, regions: list[Region]) -> None:

    if not old:
        raise MarkerError("search_replace: old_string is empty")
    occurrences = _count_occurrences(text, old)
    if occurrences == 0:
        raise MarkerError("search_replace: old_string not found")
    if occurrences > 1:
        raise MarkerError(
            f"search_replace: old_string appears {occurrences}x; include more "
            "surrounding context to make it unique"
        )
    match_start = text.find(old)
    match_end = match_start + len(old)

    for tag in (BLOCK_START, BLOCK_END, VALUE_START, VALUE_END):
        if tag in old or tag in new:
            raise MarkerError(
                f"search_replace: old_string/new_string must not contain the "
                f"marker line {tag!r}. Markers are frozen — match only the "
                "lines *between* the markers (the interior of the region). "
                "If the interior text is not unique on its own, add interior "
                "context (lines adjacent to it inside the same region), not "
                "the marker lines themselves."
            )

    for r in regions:
        if match_start >= r.start and match_end <= r.end:
            return

    straddled = next(
        (
            r for r in regions
            if (r.start <= match_start < r.end and match_end > r.end)
            or (match_start < r.start <= match_end and match_end <= r.end)
            or (match_start < r.start and match_end > r.end)
        ),
        None,
    )
    if straddled is not None:
        raise MarkerError(
            f"search_replace: match straddles the boundary of an EVOLVE-"
            f"{straddled.kind.upper()} region (match spans chars "
            f"{match_start}..{match_end}, region body is {straddled.start}.."
            f"{straddled.end}). Shrink old_string so it lies strictly between "
            "the marker lines."
        )
    raise MarkerError(
        "search_replace: match falls entirely outside every EVOLVE region — "
        "this is frozen code. Edits are only allowed strictly between "
        "'-- EVOLVE-BLOCK-START'/'-- EVOLVE-BLOCK-END' or "
        "'-- EVOLVE-VALUE-START'/'-- EVOLVE-VALUE-END' marker lines."
    )

def assert_markers_line_isolated(text: str) -> None:

    for ln in text.split("\n"):
        for tag in (BLOCK_START, BLOCK_END, VALUE_START, VALUE_END):
            if tag in ln and ln.strip() != tag:
                raise MarkerError(
                    f"edit would merge text into the marker line {tag!r} "
                    f"(resulting line: {ln.strip()!r}). Markers must stay alone "
                    "on their own line — ensure your REPLACE text ends with a "
                    "newline so it does not run into the following marker."
                )

def frozen_text(text: str, regions: list[Region]) -> str:

    out: list[str] = []
    prev = 0
    for r in regions:
        out.append(text[prev : r.start])
        prev = r.end
    out.append(text[prev:])
    return "".join(out)

def assert_only_regions_changed(before: str, after: str) -> None:

    assert_markers_line_isolated(after)
    before_regions = parse_regions(before)
    after_regions = parse_regions(after)
    if frozen_text(before, before_regions) != frozen_text(after, after_regions):
        raise MarkerError(
            "edit changed frozen code outside the EVOLVE regions (or moved a "
            "marker). Only the interior lines strictly between the markers may "
            "change."
        )

def _find_all(text: str, needle: str) -> list[int]:
    out: list[int] = []
    start = 0
    while True:
        i = text.find(needle, start)
        if i == -1:
            return out
        out.append(i)
        start = i + len(needle)

def _count_occurrences(text: str, needle: str) -> int:
    return len(_find_all(text, needle))
