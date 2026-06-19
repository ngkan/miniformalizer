import os
import re
import json
from dataclasses import dataclass, field
from typing import Optional, List, Dict, Any, Tuple
from pathlib import Path
from collections import defaultdict

from ..schema import (
    Context,
    DatasetRecord,
    Dep,
    LatexBlock,
    LatexManifest,
    LatexStatement,
)
from .definition_patterns import InlineDefinitionDetector, InlineDefinition

class LaTeXStructureExtractor:


    SECTION_PATTERNS = {
        'part': (r'\\part(?:\[[^\]]*\])?\{', 0),
        'chapter': (r'\\chapter(?:\[[^\]]*\])?\{', 1),
        'section': (r'\\section(?:\[[^\]]*\])?\{', 2),
        'subsection': (r'\\subsection(?:\[[^\]]*\])?\{', 3),
        'subsubsection': (r'\\subsubsection(?:\[[^\]]*\])?\{', 4),
    }

    _KEEP_ARG_CMDS = re.compile(
        r'\\(?:text(?:it|bf|rm|sf|tt|up|sc|md|normal)|emph|mbox|hbox|'
        r'mathrm|mathit|mathbf|mathsf|mathtt|mathcal|operatorname)\{([^}]*)\}'
    )

    _EQREF = re.compile(r'\\eqref\{([^}]*)\}')

    _DROP_ARG_CMDS = re.compile(
        r'\\(?:ref|cite|cref|Cref|autoref|hyperref|href|label|footnote)\{[^}]*\}'
    )

    _BARE_CMDS = re.compile(r'\\[a-zA-Z]+\*?\s*|\{|\}')
    _TILDE = re.compile(r'~')
    _SPACES = re.compile(r'\s+')
    def __init__(self):
        self.compiled_patterns = {
            name: (re.compile(pattern), level)
            for name, (pattern, level) in self.SECTION_PATTERNS.items()
        }

    @staticmethod
    def _extract_braced_arg(text: str, open_pos: int) -> Tuple[str, int]:

        depth = 1
        i = open_pos
        while i < len(text) and depth > 0:
            if text[i] == '{':
                depth += 1
            elif text[i] == '}':
                depth -= 1
            i += 1
        if depth != 0:
            return "", open_pos
        return text[open_pos:i - 1], i

    @classmethod
    def _eqref_label_to_text(cls, m: re.Match) -> str:
        return m.group(1)

    @classmethod
    def _clean_title(cls, raw: str) -> str:

        s = cls._EQREF.sub(cls._eqref_label_to_text, raw)
        s = cls._KEEP_ARG_CMDS.sub(r'\1', s)
        s = cls._DROP_ARG_CMDS.sub('', s)
        s = cls._BARE_CMDS.sub(' ', s)
        s = cls._TILDE.sub(' ', s)
        s = cls._SPACES.sub(' ', s)
        return s.strip()

    def extract_structure(self, latex_text: str) -> List[Dict[str, Any]]:

        markers = []

        for name, (pattern, level) in self.compiled_patterns.items():
            for match in pattern.finditer(latex_text):
                raw_title, _ = self._extract_braced_arg(latex_text, match.end())
                title = self._clean_title(raw_title)
                markers.append({
                    'type': name,
                    'title': title,
                    'level': level,
                    'position': match.start()
                })

        markers.sort(key=lambda x: x['position'])
        self._assign_section_numbers(markers)

        return markers

    def _assign_section_numbers(self, markers: List[Dict[str, Any]]) -> None:

        counters = {0: 0, 1: 0, 2: 0, 3: 0, 4: 0}

        for marker in markers:
            level = marker['level']

            for l in range(level + 1, 5):
                counters[l] = 0

            counters[level] += 1
            marker['number'] = str(counters[level])

    def get_context_at_position(self, markers: List[Dict[str, Any]],
                                position: int) -> Context:

        context = Context()

        active_markers = [m for m in markers if m['position'] <= position]
        by_level = defaultdict(list)
        for marker in active_markers:
            by_level[marker['level']].append(marker)

        if 1 in by_level and by_level[1]:
            chapter = by_level[1][-1]
            context.chapter = chapter['title']
            context.chapter_number = int(chapter['number'])

        if 2 in by_level and by_level[2]:
            section = by_level[2][-1]
            context.section = section['title']
            context.section_number = section['number']

        if 3 in by_level and by_level[3]:
            subsection = by_level[3][-1]
            context.subsection = subsection['title']
            context.subsection_number = subsection['number']

        return context

class LaTeXEnvironmentExtractor:


    THEOREM_ENVIRONMENTS = {
        'theorem', 'thm', 'theoreme',
        'lemma', 'lem',
        'proposition', 'prop',
        'corollary', 'cor',
        'corollaire',
        'definition', 'def', 'dfn',
        'example', 'ex', 'exam',
        'remark', 'rem', 'remark*',
        'note', 'notes',
        'conjecture', 'conj',
        'problem', 'prob',
        'question', 'quest',
        'answer', 'ans',
        'solution', 'sol',
        'algorithm', 'alg',
        'axiom', 'axiom',
        'assumption', 'asm',
        'hypothesis', 'hyp',
    }

    PROOF_ENVIRONMENTS = {'proof', 'proof*', 'pf', 'proof[proof]'}

    ENV_BEGIN_PATTERN = re.compile(r'\\begin\{([^}]+)\}')
    LABEL_PATTERN = re.compile(r'\\label\{([^}]+)\}')
    CAPTION_PATTERN = re.compile(r'\\caption\{([^}]+)\}')

    def extract_environments(self, latex_text: str) -> List[LatexBlock]:

        blocks: List[LatexBlock] = []
        begins = list(self.ENV_BEGIN_PATTERN.finditer(latex_text))

        for begin_match in begins:
            env_name = begin_match.group(1).strip()
            start_pos = begin_match.start()

            kind = self._classify_environment(env_name)
            if kind is None:
                continue

            if kind == 'proof':
                continue

            end_pattern = re.compile(r'\\end\{' + re.escape(env_name) + r'\}')
            end_match = end_pattern.search(latex_text, begin_match.end())

            if not end_match:
                continue

            end_pos = end_match.end()

            text_after = latex_text[end_pos:]
            adjacent_proof = re.match(r'\s*\\begin\{(proof[^}]*)\}', text_after)
            if adjacent_proof:
                proof_env = adjacent_proof.group(1)
                proof_end = re.compile(r'\\end\{' + re.escape(proof_env) + r'\}')
                proof_end_match = proof_end.search(text_after, adjacent_proof.end())
                if proof_end_match:
                    end_pos = end_pos + proof_end_match.end()

            content = latex_text[begin_match.start():end_pos]

            labels = self.LABEL_PATTERN.findall(content)
            number = self._extract_number(content, env_name)

            blocks.append(LatexBlock(
                index=len(blocks),
                kind=kind,
                content=content,
                start_pos=start_pos,
                end_pos=end_pos,
                label=labels[0] if labels else None,
                number=number,
                extracted_labels=labels,
            ))

        return blocks

    def _classify_environment(self, env_name: str) -> Optional[str]:

        env_lower = env_name.lower().strip()

        if env_lower.startswith('proof'):
            return 'proof'

        if env_lower in self.THEOREM_ENVIRONMENTS:
            return env_lower.split('*')[0]

        return None

    def _extract_number(self, content: str, env_name: str) -> Optional[str]:

        number_pattern = re.compile(
            r'\\begin\{' + re.escape(env_name) + r'\}\[([^\]]+)\]'
        )
        match = number_pattern.search(content)
        if match:
            arg = match.group(1)
            num_match = re.search(r'(\d+(?:\.\d+)*)', arg)
            if num_match:
                return num_match.group(1)

        return None

class LaTeXToJSONConverter:


    NUMBER_COMPONENTS_PATTERN = re.compile(r'(\d+)')

    def __init__(self, source_name: str = "unknown",
                 inline_def_threshold: int = 3):

        self.source_name = source_name
        self.structure_extractor = LaTeXStructureExtractor()
        self.env_extractor = LaTeXEnvironmentExtractor()
        self.inline_detector = (InlineDefinitionDetector(threshold=inline_def_threshold)
                                if inline_def_threshold > 0 else None)

    def convert(self, latex_text: str) -> List[DatasetRecord]:

        structure_markers = self.structure_extractor.extract_structure(latex_text)
        blocks = self.env_extractor.extract_environments(latex_text)

        annotated: List[Tuple[int, DatasetRecord]] = []
        for idx, block in enumerate(blocks):
            context = self.structure_extractor.get_context_at_position(
                structure_markers, block.start_pos
            )

            number_components = self._extract_number_components(block)
            dependencies = self._extract_dependencies(block, blocks, idx)
            content, proof = self._separate_statement_proof(block)
            citations = self._extract_citations(block.content)

            record = DatasetRecord(
                index=idx,
                label=block.label or block.number or f"Item {idx + 1}",
                env=block.kind,
                number_components=number_components,
                extracted_labels=block.extracted_labels,
                context=context,
                content=content,
                dependencies=dependencies,
                proof=proof,
                citations=citations,
            )
            annotated.append((block.start_pos, record))

        if self.inline_detector is not None:
            inline_defs = self.inline_detector.detect(latex_text, blocks)
            for idef in inline_defs:
                record = self._inline_to_record(idef, structure_markers)
                annotated.append((idef.start_pos, record))

        annotated.sort(key=lambda pair: pair[0])
        records = []
        for i, (_pos, rec) in enumerate(annotated):
            rec.index = i
            records.append(rec)

        return records

    def _extract_number_components(self, block: LatexBlock) -> List[int]:

        if block.number:
            matches = self.NUMBER_COMPONENTS_PATTERN.findall(block.number)
            if matches:
                return [int(m) for m in matches]

        if block.label:
            matches = self.NUMBER_COMPONENTS_PATTERN.findall(block.label)
            if matches:
                return [int(m) for m in matches]

        return []

    def _extract_dependencies(self, block: LatexBlock,
                              all_blocks: List[LatexBlock],
                              current_idx: int) -> List[str]:

        ref_pattern = re.compile(r'\\ref\{([^}]+)\}')
        refs = ref_pattern.findall(block.content)

        dependencies = []
        for ref in refs:
            for other_block in all_blocks[:current_idx]:
                if ref in other_block.extracted_labels:
                    dependencies.append(other_block.label or ref)
                    break

        return dependencies

    @staticmethod
    def _extract_citations(content: str) -> List[str]:

        keys: List[str] = []
        for match in _CITE_RE_DOC.finditer(content):
            for key in match.group(1).split(","):
                key = key.strip()
                if key and key not in keys:
                    keys.append(key)
        return keys

    @staticmethod
    def _extract_metadata(latex_text: str) -> Tuple[str, List[str], str]:

        def _first_braced(pattern: re.Pattern) -> str:
            m = pattern.search(latex_text)
            if not m:
                return ""
            content, _ = _braced_arg(latex_text, m.end() - 1)
            return content.strip()

        title = _first_braced(_TITLE_RE)
        author_raw = _first_braced(_AUTHOR_RE)
        authors = (
            [a.strip() for a in re.split(r"\\and|,", author_raw) if a.strip()]
            if author_raw
            else []
        )
        ab_match = _ABSTRACT_RE.search(latex_text)
        abstract = ab_match.group(1).strip() if ab_match else ""
        return title, authors, abstract

    def _separate_statement_proof(self, block: LatexBlock) -> Tuple[str, str]:

        content = block.content

        if block.kind == 'proof':
            proof_content = re.sub(
                r'\\begin\{proof[^}]*\}', '', content
            )
            proof_content = re.sub(
                r'\\end\{proof[^}]*\}', '', proof_content
            ).strip()
            return "", proof_content

        proof_match = re.search(
            r'\\begin\{proof[^}]*\}(.*?)\\end\{proof[^}]*\}',
            content,
            re.DOTALL
        )

        if proof_match:
            statement = content[:proof_match.start()].strip()
            proof = proof_match.group(1).strip()
            return statement, proof

        return content, ""

    def _inline_to_record(self, idef: InlineDefinition,
                          structure_markers: List[Dict[str, Any]]) -> DatasetRecord:

        context = self.structure_extractor.get_context_at_position(
            structure_markers, idef.start_pos,
        )

        number_components: List[int] = []
        if idef.label:
            matches = self.NUMBER_COMPONENTS_PATTERN.findall(idef.label)
            if matches:
                number_components = [int(m) for m in matches]

        return DatasetRecord(
            index=0,
            label=idef.label or f"InlineDef at pos {idef.start_pos}",
            env="inlinedef",
            number_components=number_components,
            extracted_labels=idef.extracted_labels,
            context=context,
            content=idef.content,
            dependencies=[],
            proof="",
        )

    def convert_to_json(self, latex_text: str,
                        output_path: Optional[str] = None,
                        indent: int = 2) -> str:

        records = self.convert(latex_text)
        data = [record.to_dict() for record in records]
        json_str = json.dumps(data, indent=indent, ensure_ascii=False)

        if output_path:
            with open(output_path, 'w', encoding='utf-8') as f:
                f.write(json_str)
            print(f"JSON output saved to: {output_path}")

        return json_str

    def convert_to_manifest(self, latex_text: str) -> LatexManifest:

        title, authors, abstract = self._extract_metadata(latex_text)
        records = self.convert(latex_text)

        all_labels: set[str] = set()
        for r in records:
            if r.label:
                all_labels.add(r.label)
            all_labels.update(r.extracted_labels)

        statements: List[LatexStatement] = []
        unresolved: List[str] = []

        for r in records:
            deps = [Dep(name=d, kind="statement") for d in r.dependencies]

            refs_in_body = _REF_RE_DOC.findall(r.content)
            for ref in refs_in_body:
                if ref not in all_labels:
                    unresolved.append(ref)

            stmt = LatexStatement(
                src=self.source_name,
                index=r.index,
                name=r.label,
                env=r.env,
                number_components=r.number_components,
                extracted_latex_labels=r.extracted_labels,
                context=r.context,
                content=r.content,
                dependencies=deps,
                proof=r.proof,
                role=None,
                role_rationale="",
                citations=r.citations,
            )
            statements.append(stmt)

        return LatexManifest(
            src=self.source_name,
            title=title,
            authors=authors,
            abstract=abstract,
            statements=statements,
            unresolved_refs=sorted(set(unresolved)),
        )

def convert_latex_to_json(latex_path: str,
                          output_path: Optional[str] = None,
                          source_name: Optional[str] = None) -> List[DatasetRecord]:

    with open(latex_path, 'r', encoding='utf-8') as f:
        latex_text = f.read()

    if source_name is None:
        source_name = Path(latex_path).stem

    converter = LaTeXToJSONConverter(source_name=source_name)
    records = converter.convert(latex_text)

    if output_path:
        converter.convert_to_json(latex_text, output_path=output_path)

    return records

def strip_latex_comments(content: str) -> str:

    return re.sub(r'(?<!\\)%[^\n]*', '', content)

def flatten_latex_file(input_path: str, output_path: Optional[str] = None) -> str:

    input_pattern = re.compile(r'\\(?:input|include)\{([^}]+)\}')

    with open(input_path, 'r', encoding='utf-8', errors='replace') as file:
        content = file.read()

    content = strip_latex_comments(content)

    def replace_match(match):
        filename = match.group(1)
        if not filename.endswith('.tex'):
            filename += '.tex'

        base_dir = os.path.dirname(input_path)
        full_path = os.path.join(base_dir, filename)

        if os.path.exists(full_path):
            return flatten_latex_file(full_path)
        else:
            print(f"Warning: Could not find {full_path}")
            return match.group(0)

    flattened = input_pattern.sub(replace_match, content)

    if output_path:
        with open(output_path, 'w+', encoding='utf-8') as f:
            f.write(flattened)
        print(f"Flattened LaTeX written to: {output_path}")

    return flattened

_TITLE_RE = re.compile(r'\\title\s*\{')
_AUTHOR_RE = re.compile(r'\\author\s*\{')
_ABSTRACT_RE = re.compile(r'\\begin\{abstract\}(.*?)\\end\{abstract\}', re.DOTALL)
_REF_RE_DOC = re.compile(r'\\(?:ref|eqref|autoref|cref|Cref)\{([^}]+)\}')
_CITE_RE_DOC = re.compile(r'\\cite[a-zA-Z]*\{([^}]+)\}')

def _braced_arg(text: str, start: int) -> Tuple[str, int]:

    if start >= len(text) or text[start] != '{':
        return "", start
    depth = 1
    i = start + 1
    while i < len(text) and depth > 0:
        c = text[i]
        if c == '{':
            depth += 1
        elif c == '}':
            depth -= 1
        i += 1
    if depth != 0:
        return "", start
    return text[start + 1:i - 1], i

def main():

    import argparse

    parser = argparse.ArgumentParser(
        description="Convert LaTeX mathematical documents to JSON format"
    )
    parser.add_argument("input", help="Input LaTeX file path")
    parser.add_argument("-o", "--output", help="Output JSON file path (default: stdout)")
    parser.add_argument("--source-name", help="Source document name (default: input filename)")
    parser.add_argument(
        "--format",
        choices=("records", "manifest"),
        default="records",
        help="Output format (default: records).",
    )
    parser.add_argument(
        "--inline-defs",
        action="store_true",
        help="(manifest mode) Enable inline-definition detection in prose.",
    )
    parser.add_argument("--stats", action="store_true", help="Print extraction stats.")

    args = parser.parse_args()

    try:
        if args.format == "manifest":
            with open(args.input, 'r', encoding='utf-8') as f:
                latex_text = f.read()
            latex_text = flatten_latex_file(args.input)
            source_name = args.source_name or Path(args.input).stem
            converter = LaTeXToJSONConverter(
                source_name=source_name,
                inline_def_threshold=3 if args.inline_defs else 0,
            )
            manifest = converter.convert_to_manifest(latex_text)
            if args.output:
                manifest.save_to_json(args.output)
                print(f"Wrote manifest ({len(manifest.statements)} statements) to {args.output}")
            else:
                print(manifest.to_json())
            if args.stats:
                _print_manifest_stats(manifest)
            return

        records = convert_latex_to_json(
            args.input, output_path=args.output, source_name=args.source_name
        )

        if args.stats:
            print(f"\nExtraction Statistics:")
            print(f"  Total items: {len(records)}")
            env_counts = defaultdict(int)
            proof_count = 0
            for record in records:
                if record.proof:
                    proof_count += 1
                env_counts[record.env] += 1
            print(f"  Items with proofs: {proof_count}")
            print(f"  By environment type:")
            for env, count in sorted(env_counts.items()):
                print(f"    {env}: {count}")

        if not args.output:
            data = [record.to_dict() for record in records]
            print(json.dumps(data, indent=2, ensure_ascii=False))

    except FileNotFoundError:
        print(f"Error: File not found: {args.input}")
        exit(1)
    except Exception as e:
        print(f"Error: {e}")
        exit(1)

def _print_manifest_stats(manifest: LatexManifest) -> None:

    env_counts: Dict[str, int] = {}
    proof_count = 0
    cite_count = 0
    for s in manifest.statements:
        env_counts[s.env] = env_counts.get(s.env, 0) + 1
        if s.proof:
            proof_count += 1
        if s.citations:
            cite_count += 1
    print(f"\nManifest Statistics:")
    print(f"  Source: {manifest.src}")
    print(f"  Title: {manifest.title!r}")
    print(f"  Total statements: {len(manifest.statements)}")
    print(f"  With proofs: {proof_count}")
    print(f"  With citations: {cite_count}")
    print(f"  Unresolved refs: {len(manifest.unresolved_refs)}")
    print(f"  By environment type:")
    for env, count in sorted(env_counts.items()):
        print(f"    {env}: {count}")

def convert_latex_to_manifest(
    latex_path: str,
    output_path: Optional[str] = None,
    source_name: Optional[str] = None,
    inline_defs: bool = False,
) -> LatexManifest:

    if source_name is None:
        source_name = Path(latex_path).stem
    flattened = flatten_latex_file(latex_path)
    converter = LaTeXToJSONConverter(
        source_name=source_name,
        inline_def_threshold=3 if inline_defs else 0,
    )
    manifest = converter.convert_to_manifest(flattened)
    if output_path:
        manifest.save_to_json(output_path)
    return manifest

if __name__ == "__main__":
    main()