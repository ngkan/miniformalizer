from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import List, Optional, Tuple

DEF_LABEL_PATTERN = re.compile(
    r'\\label\{(def(?:inition)?|not(?:ation)?|term|concept|notn)[:_\-\s][^}]*\}',
    re.IGNORECASE,
)

EMPH_TERM_PATTERN = re.compile(
    r'\\(?:textit|textbf|emph)\{([^}]{1,80})\}'
)

STRONG_PATTERNS: List[Tuple[str, int]] = [
    (r'we\s+(?:now\s+)?(?:formally\s+)?define', 3),
    (r'is\s+(?:called|said\s+to\s+be|termed|known\s+as)', 3),
    (r'(?:we|let\s+us)\s+say\s+that', 2),
    (r'shall\s+(?:be|say\s+that)', 2),
    (r'(?:we|let\s+us)\s+call', 2),
]

WEAK_PATTERNS: List[Tuple[str, int]] = [
    (r'(?:we|let\s+us)\s+(?:denote|write)', 1),
    (r'\bif\s+and\s+only\s+if\b', 1),
    (r'\bprovided\s+that\b', 1),
    (r'\bwhenever\s+(?:it|the|a|an)\b', 1),
    (r'\bsatisf(?:y|ies)\s+the\s+following\b', 1),
]

def _strip_math(text: str) -> str:


    text = re.sub(r'\\\[.*?\\\]', ' MATH ', text, flags=re.DOTALL)
    text = re.sub(r'\$\$.*?\$\$', ' MATH ', text, flags=re.DOTALL)

    text = re.sub(r'(?<!\\)\$[^$]+\$', ' MATH ', text)

    text = re.sub(r'\\\(.*?\\\)', ' MATH ', text, flags=re.DOTALL)
    return text

def _clean_for_matching(text: str) -> str:

    text = _strip_math(text)

    text = re.sub(
        r'\\(?:ref|cite|cref|Cref|autoref|label|footnote|eqref|url|href|hyperref)\{[^}]*\}',
        '', text,
    )

    text = re.sub(
        r'\\(?:textit|textbf|emph|textsc|texttt|textsf|textit|textnormal|emph|underline)\{',
        '', text,
    )

    text = re.sub(r'\\[a-zA-Z]+\*?\s*', ' ', text)
    text = re.sub(r'[{}]', ' ', text)
    text = re.sub(r'~', ' ', text)
    text = re.sub(r'\s+', ' ', text)
    return text.strip()

def _score_paragraph(raw_text: str, cleaned_text: str) -> Tuple[int, List[str]]:

    score = 0
    reasons: List[str] = []

    if DEF_LABEL_PATTERN.search(raw_text):
        score += 3
        reasons.append("def_label")

    emph_terms = EMPH_TERM_PATTERN.findall(raw_text)
    if emph_terms:
        short = [t for t in emph_terms if len(t.split()) <= 5]
        if short:
            score += 1
            reasons.append(f"emph_term:{short[0][:40]}")

    strong_hit = False
    for pattern, weight in STRONG_PATTERNS:
        if re.search(pattern, cleaned_text, re.IGNORECASE):
            score += weight
            reasons.append(f"strong:{pattern[:35]}")
            strong_hit = True
            break

    weak_total = 0
    for pattern, weight in WEAK_PATTERNS:
        if re.search(pattern, cleaned_text, re.IGNORECASE):
            weak_total += weight
    if weak_total > 0:
        capped = min(weak_total, 2)
        score += capped
        reasons.append(f"weak:{weak_total}")

    return score, reasons

_PARBREAK = re.compile(r'\n\s*\n|\\par\b')

@dataclass
class InlineDefinition:

    content: str
    start_pos: int
    end_pos: int
    label: Optional[str] = None
    extracted_labels: List[str] = field(default_factory=list)
    score: int = 0
    reasons: List[str] = field(default_factory=list)

def _find_paragraphs(text: str) -> List[Tuple[int, int]]:

    breaks = [0] + [m.end() for m in _PARBREAK.finditer(text)] + [len(text)]
    spans: List[Tuple[int, int]] = []
    for i in range(len(breaks) - 1):
        start = breaks[i]
        end = breaks[i + 1]
        body = text[start:end].strip()
        if len(body) < 30:
            continue

        if body.startswith('\\') and '\n' not in body:
            continue
        spans.append((start, end))
    return spans

def _spans_overlap(a_start: int, a_end: int, b_start: int, b_end: int) -> bool:
    return a_start < b_end and b_start < a_end

class InlineDefinitionDetector:


    def __init__(self, threshold: int = 3) -> None:
        self.threshold = threshold

    def detect(self, latex_text: str,
               existing_blocks: List,
               ) -> List[InlineDefinition]:

        para_spans = _find_paragraphs(latex_text)
        if not para_spans:
            return []

        results: List[InlineDefinition] = []

        for p_start, p_end in para_spans:

            if any(_spans_overlap(p_start, p_end, b.start_pos, b.end_pos)
                   for b in existing_blocks):
                continue

            raw = latex_text[p_start:p_end].strip()
            cleaned = _clean_for_matching(raw)
            score, reasons = _score_paragraph(raw, cleaned)

            if score < self.threshold:
                continue

            labels = re.findall(r'\\label\{([^}]+)\}', raw)

            best_label: Optional[str] = None
            for lb in labels:
                if re.match(r'def(?:inition)?[:_\-\s]', lb, re.IGNORECASE):
                    best_label = lb
                    break
            if best_label is None and labels:
                best_label = labels[0]
            if best_label is None:
                em = EMPH_TERM_PATTERN.search(raw)
                if em:
                    best_label = em.group(1).strip()

            results.append(InlineDefinition(
                content=raw,
                start_pos=p_start,
                end_pos=p_end,
                label=best_label,
                extracted_labels=labels,
                score=score,
                reasons=reasons,
            ))

        return results
