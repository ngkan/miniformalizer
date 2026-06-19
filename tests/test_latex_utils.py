import pytest

from miniformalizer.utils.latex_utils import (
    LaTeXEnvironmentExtractor,
    LaTeXStructureExtractor,
    LaTeXToJSONConverter,
    LatexStatement,
)
from miniformalizer.schema import Context, DatasetRecord, Dep, LatexBlock, LatexManifest

EXT = LaTeXEnvironmentExtractor()
STRUCT = LaTeXStructureExtractor()

def _make_block(content: str, kind: str = "theorem") -> LatexBlock:
    return LatexBlock(index=0, kind=kind, content=content, start_pos=0,
                      end_pos=len(content))

class TestAssignSectionNumbers:
    def test_single_chapter(self):
        latex = r"\chapter{Intro}"
        markers = STRUCT.extract_structure(latex)
        assert markers[0]["number"] == "1"

    def test_multiple_chapters(self):
        latex = r"\chapter{A}" + "\n" + r"\chapter{B}"
        markers = STRUCT.extract_structure(latex)
        numbers = [m["number"] for m in markers]
        assert numbers == ["1", "2"]

    def test_section_counter_resets_after_new_chapter(self):
        latex = r"\chapter{A}" + "\n" + r"\section{s1}" + "\n" + r"\chapter{B}" + "\n" + r"\section{s2}"
        markers = STRUCT.extract_structure(latex)
        by_title = {m["title"]: m["number"] for m in markers}
        assert by_title["s1"] == "1"
        assert by_title["s2"] == "1"

    def test_subsection_counter_resets_after_new_section(self):
        latex = (r"\section{S1}" + "\n" + r"\subsection{sub1}" + "\n"
                 + r"\section{S2}" + "\n" + r"\subsection{sub2}")
        markers = STRUCT.extract_structure(latex)
        by_title = {m["title"]: m["number"] for m in markers}
        assert by_title["sub1"] == "1"
        assert by_title["sub2"] == "1"

    def test_section_increments_independently(self):
        latex = r"\section{A}" + "\n" + r"\section{B}" + "\n" + r"\section{C}"
        markers = STRUCT.extract_structure(latex)
        numbers = [m["number"] for m in markers]
        assert numbers == ["1", "2", "3"]

    def test_no_part_prefix(self):
        latex = r"\chapter{Ch1}" + "\n" + r"\section{Sec1}"
        markers = STRUCT.extract_structure(latex)

        ch = next(m for m in markers if m["title"] == "Ch1")
        sec = next(m for m in markers if m["title"] == "Sec1")
        assert ch["number"] == "1"
        assert sec["number"] == "1"
        assert "." not in ch["number"]

class TestGetContextAtPosition:
    def test_chapter_number_is_int_not_zero(self):
        latex = r"\chapter{Real Numbers}" + "\n" + r"\section{Axioms}"
        markers = STRUCT.extract_structure(latex)
        pos = len(latex)
        ctx = STRUCT.get_context_at_position(markers, pos)
        assert ctx.chapter_number == 1
        assert ctx.chapter == "Real Numbers"

    def test_second_chapter(self):
        latex = r"\chapter{Ch1}" + "\n\n" + r"\chapter{Ch2}"
        markers = STRUCT.extract_structure(latex)
        pos = len(latex)
        ctx = STRUCT.get_context_at_position(markers, pos)
        assert ctx.chapter_number == 2

    def test_section_number_correct(self):
        latex = r"\chapter{Ch}" + "\n" + r"\section{Intro}" + "\n" + r"\section{Body}"
        markers = STRUCT.extract_structure(latex)
        pos = len(latex)
        ctx = STRUCT.get_context_at_position(markers, pos)
        assert ctx.section_number == "2"
        assert ctx.section == "Body"

    def test_empty_context_before_any_header(self):
        latex = r"\chapter{Ch}"
        markers = STRUCT.extract_structure(latex)

        ctx = STRUCT.get_context_at_position(markers, -1)
        assert ctx.chapter_number is None
        assert ctx.chapter == ""

    def test_subsection_populated(self):
        latex = r"\chapter{C}" + "\n" + r"\section{S}" + "\n" + r"\subsection{Sub}"
        markers = STRUCT.extract_structure(latex)
        ctx = STRUCT.get_context_at_position(markers, len(latex))
        assert ctx.subsection == "Sub"
        assert ctx.subsection_number == "1"

    def test_context_respects_position(self):
        chapter_text = r"\chapter{Ch1}" + "\n"
        section_text = r"\section{Sec1}" + "\n"
        latex = chapter_text + section_text + r"\section{Sec2}"
        markers = STRUCT.extract_structure(latex)

        pos = len(chapter_text + section_text) - 1
        ctx = STRUCT.get_context_at_position(markers, pos)
        assert ctx.section == "Sec1"

class TestClassifyEnvironment:
    def test_theorem(self):
        assert EXT._classify_environment("theorem") == "theorem"

    def test_lemma(self):
        assert EXT._classify_environment("lemma") == "lemma"

    def test_definition(self):
        assert EXT._classify_environment("definition") == "definition"

    def test_proof_is_proof(self):
        assert EXT._classify_environment("proof") == "proof"

    def test_proof_star_is_proof(self):
        assert EXT._classify_environment("proof*") == "proof"

    def test_unknown_is_none(self):
        assert EXT._classify_environment("figure") is None
        assert EXT._classify_environment("tabular") is None

    def test_case_insensitive(self):
        assert EXT._classify_environment("Theorem") == "theorem"
        assert EXT._classify_environment("LEMMA") == "lemma"

class TestExtractNumber:
    def test_optional_arg_number(self):
        content = r"\begin{theorem}[1.2.3] statement \end{theorem}"
        assert EXT._extract_number(content, "theorem") == "1.2.3"

    def test_optional_arg_text_with_number(self):
        content = r"\begin{lemma}[Lemma 3.5] statement \end{lemma}"
        assert EXT._extract_number(content, "lemma") == "3.5"

    def test_no_optional_arg(self):
        content = r"\begin{theorem} statement \end{theorem}"
        assert EXT._extract_number(content, "theorem") is None

    def test_optional_arg_no_number(self):
        content = r"\begin{remark}[Note] text \end{remark}"
        assert EXT._extract_number(content, "remark") is None

class TestExtractEnvironments:
    def test_simple_theorem_extracted(self):
        latex = r"\begin{theorem} A equals B. \end{theorem}"
        blocks = EXT.extract_environments(latex)
        assert len(blocks) == 1
        assert blocks[0].kind == "theorem"

    def test_standalone_proof_skipped(self):
        latex = r"\begin{proof} trivial. \end{proof}"
        blocks = EXT.extract_environments(latex)
        assert blocks == []

    def test_label_extracted(self):
        latex = r"\begin{lemma}\label{lem:main} statement \end{lemma}"
        blocks = EXT.extract_environments(latex)
        assert blocks[0].label == "lem:main"
        assert "lem:main" in blocks[0].extracted_labels

    def test_multiple_labels(self):
        latex = r"\begin{theorem}\label{thm:a}\label{thm:b} S \end{theorem}"
        blocks = EXT.extract_environments(latex)
        assert blocks[0].extracted_labels == ["thm:a", "thm:b"]

    def test_multiple_blocks(self):
        latex = (r"\begin{definition} D \end{definition}" + "\n"
                 + r"\begin{theorem} T \end{theorem}")
        blocks = EXT.extract_environments(latex)
        assert len(blocks) == 2
        assert blocks[0].kind == "definition"
        assert blocks[1].kind == "theorem"

    def test_adjacent_proof_absorbed(self):

        latex = (r"\begin{theorem} Statement. \end{theorem}" + "\n"
                 + r"\begin{proof} Because... \end{proof}")
        blocks = EXT.extract_environments(latex)
        assert len(blocks) == 1
        assert r"\begin{proof}" in blocks[0].content
        assert r"\end{proof}" in blocks[0].content

    def test_adjacent_proof_star_absorbed(self):
        latex = (r"\begin{lemma} S \end{lemma}" + "\n"
                 + r"\begin{proof*} P \end{proof*}")
        blocks = EXT.extract_environments(latex)
        assert len(blocks) == 1
        assert r"\begin{proof*}" in blocks[0].content

    def test_non_adjacent_proof_not_absorbed(self):

        latex = (r"\begin{theorem} T1 \end{theorem}" + "\n"
                 + r"\begin{remark} R \end{remark}" + "\n"
                 + r"\begin{proof} P \end{proof}")
        blocks = EXT.extract_environments(latex)

        thm = next(b for b in blocks if b.kind == "theorem")
        assert r"\begin{proof}" not in thm.content

    def test_proof_absorbed_only_whitespace_between(self):
        latex = r"\begin{theorem} S \end{theorem}" + "\n\n\n" + r"\begin{proof} P \end{proof}"
        blocks = EXT.extract_environments(latex)
        assert r"\begin{proof}" in blocks[0].content

    def test_definition_no_proof_attached(self):

        latex = (r"\begin{definition} D \end{definition}" + "\n"
                 + r"\begin{theorem} T \end{theorem}")
        blocks = EXT.extract_environments(latex)
        assert len(blocks) == 2
        assert r"\begin{theorem}" not in blocks[0].content

class TestSeparateStatementProof:
    def _conv(self):
        return LaTeXToJSONConverter()

    def test_no_proof_returns_full_content(self):
        block = _make_block(r"\begin{theorem} S \end{theorem}")
        content, proof = self._conv()._separate_statement_proof(block)
        assert content == r"\begin{theorem} S \end{theorem}"
        assert proof == ""

    def test_proof_embedded_inside_block(self):
        raw = (r"\begin{theorem} S \end{theorem}" + "\n"
               + r"\begin{proof} Because X. \end{proof}")
        block = _make_block(raw)
        content, proof = self._conv()._separate_statement_proof(block)
        assert "S" in content
        assert "Because X." in proof
        assert r"\begin{proof}" not in proof
        assert r"\end{proof}" not in proof

    def test_proof_content_stripped(self):
        raw = (r"\begin{theorem} S \end{theorem}" + "\n"
               + r"\begin{proof}   trimmed   \end{proof}")
        block = _make_block(raw)
        _, proof = self._conv()._separate_statement_proof(block)
        assert proof == "trimmed"

class TestConverterIntegration:
    LATEX = (
        r"\chapter{Numbers}" + "\n"
        r"\section{Basics}" + "\n"
        r"\begin{definition}\label{def:nat} Natural numbers are... \end{definition}" + "\n"
        r"\begin{theorem}\label{thm:inf} There are infinitely many primes. \end{theorem}" + "\n"
        r"\begin{proof} By contradiction. \end{proof}"
    )

    def test_returns_dataset_records(self):
        conv = LaTeXToJSONConverter(source_name="test")
        records = conv.convert(self.LATEX)
        assert all(isinstance(r, DatasetRecord) for r in records)

    def test_record_count(self):
        records = LaTeXToJSONConverter().convert(self.LATEX)
        assert len(records) == 2

    def test_indices_assigned(self):
        records = LaTeXToJSONConverter().convert(self.LATEX)
        assert [r.index for r in records] == [0, 1]

    def test_env_types(self):
        records = LaTeXToJSONConverter().convert(self.LATEX)
        envs = [r.env for r in records]
        assert "definition" in envs
        assert "theorem" in envs

    def test_proof_attached_to_theorem(self):
        records = LaTeXToJSONConverter().convert(self.LATEX)
        thm = next(r for r in records if r.env == "theorem")
        assert "contradiction" in thm.proof

    def test_definition_has_no_proof(self):
        records = LaTeXToJSONConverter().convert(self.LATEX)
        defn = next(r for r in records if r.env == "definition")
        assert defn.proof == ""

    def test_context_chapter_populated(self):
        records = LaTeXToJSONConverter().convert(self.LATEX)
        for r in records:
            assert r.context.chapter == "Numbers"
            assert r.context.chapter_number == 1

    def test_context_section_populated(self):
        records = LaTeXToJSONConverter().convert(self.LATEX)
        for r in records:
            assert r.context.section == "Basics"

    def test_extracted_labels(self):
        records = LaTeXToJSONConverter().convert(self.LATEX)
        defn = next(r for r in records if r.env == "definition")
        assert "def:nat" in defn.extracted_labels

    def test_dependency_via_ref(self):
        latex = (
            r"\begin{definition}\label{def:foo} Foo is bar. \end{definition}" + "\n"
            r"\begin{theorem} By \ref{def:foo}, done. \end{theorem}"
        )
        records = LaTeXToJSONConverter().convert(latex)
        thm = next(r for r in records if r.env == "theorem")
        assert len(thm.dependencies) == 1

class TestLatexStatementSerialization:
    def _sample(self) -> LatexStatement:
        return LatexStatement(
            src="test-book",
            index=3,
            name="Lemma 1.2",
            env="lemma",
            number_components=[1, 2],
            extracted_latex_labels=["lem:foo"],
            context=Context(chapter_number=1, chapter="Intro",
                            section_number="2", section="Setup"),
            content=r"\begin{lemma} X \end{lemma}",
            dependencies=[Dep(name="def:bar", kind="statement")],
            proof="Trivial.",
        )

    def test_to_dict_keys(self):
        d = self._sample().to_dict()
        for key in ("src", "index", "name", "env", "number_components",
                    "extracted_latex_labels", "context", "content", "dependencies", "proof"):
            assert key in d

    def test_roundtrip_json(self):
        s = self._sample()
        restored = LatexStatement.from_json(s.to_json())
        assert restored.index == s.index
        assert restored.name == s.name
        assert restored.proof == s.proof
        assert restored.context.chapter_number == s.context.chapter_number
        assert restored.number_components == s.number_components

    def test_has_proof(self):
        s = self._sample()
        assert s.has_proof()
        s.proof = "   "
        assert not s.has_proof()

    def test_is_proof_target(self):
        s = self._sample()
        assert s.is_proof_target()

class TestConvertToManifest:
    LATEX = (
        r"\title{Sample Paper}" + "\n"
        r"\author{Alice \and Bob}" + "\n"
        r"\begin{abstract}We prove theorems.\end{abstract}" + "\n"
        r"\chapter{Main}" + "\n"
        r"\section{Results}" + "\n"
        r"\begin{definition}\label{def:foo}"
        r"A \emph{foo} is a bar.\end{definition}" + "\n"
        r"\begin{theorem}\label{thm:main}"
        r"All foos are baz, by \ref{def:foo} and \cite{ref42}.\end{theorem}" + "\n"
        r"\begin{proof}Trivial.\end{proof}"
    )

    def test_returns_manifest(self):
        m = LaTeXToJSONConverter(source_name="test").convert_to_manifest(self.LATEX)
        assert isinstance(m, LatexManifest)

    def test_metadata(self):
        m = LaTeXToJSONConverter(source_name="test").convert_to_manifest(self.LATEX)
        assert m.title == "Sample Paper"
        assert m.authors == ["Alice", "Bob"]
        assert "theorems" in m.abstract

    def test_src_set(self):
        m = LaTeXToJSONConverter(source_name="arxiv-1234").convert_to_manifest(self.LATEX)
        assert m.src == "arxiv-1234"
        for s in m.statements:
            assert s.src == "arxiv-1234"

    def test_statement_count(self):
        m = LaTeXToJSONConverter().convert_to_manifest(self.LATEX)
        assert len(m.statements) == 2

    def test_citations_extracted(self):
        m = LaTeXToJSONConverter().convert_to_manifest(self.LATEX)
        thm = next(s for s in m.statements if s.env == "theorem")
        assert "ref42" in thm.citations

    def test_definition_no_citations(self):
        m = LaTeXToJSONConverter().convert_to_manifest(self.LATEX)
        defn = next(s for s in m.statements if s.env == "definition")
        assert defn.citations == []

    def test_deps_are_dep_objects(self):
        m = LaTeXToJSONConverter().convert_to_manifest(self.LATEX)
        thm = next(s for s in m.statements if s.env == "theorem")
        assert len(thm.dependencies) == 1
        assert thm.dependencies[0].name == "def:foo"
        assert thm.dependencies[0].kind == "statement"

    def test_role_is_none(self):
        m = LaTeXToJSONConverter().convert_to_manifest(self.LATEX)
        for s in m.statements:
            assert s.role is None
            assert s.role_rationale == ""

    def test_unresolved_refs(self):
        latex = (
            r"\begin{theorem}\label{thm:x} By \ref{thm:missing}.\end{theorem}"
        )
        m = LaTeXToJSONConverter().convert_to_manifest(latex)
        assert "thm:missing" in m.unresolved_refs

    def test_proof_separated(self):
        m = LaTeXToJSONConverter().convert_to_manifest(self.LATEX)
        thm = next(s for s in m.statements if s.env == "theorem")
        assert "Trivial" in thm.proof
        assert r"\begin{proof}" not in thm.proof
        assert r"\begin{proof}" not in thm.content

    def test_multi_key_cite_split(self):
        latex = (
            r"\begin{theorem}\label{thm:x}"
            r"Foo \cite{ref1,ref2,ref3} bar.\end{theorem}"
        )
        m = LaTeXToJSONConverter().convert_to_manifest(latex)
        thm = m.statements[0]
        assert thm.citations == ["ref1", "ref2", "ref3"]

    def test_cite_deduplicated(self):
        latex = (
            r"\begin{theorem}\label{thm:x}"
            r"\cite{ref1} and \cite{ref1}.\end{theorem}"
        )
        m = LaTeXToJSONConverter().convert_to_manifest(latex)
        assert m.statements[0].citations == ["ref1"]

    def test_dataset_records_also_have_citations(self):

        records = LaTeXToJSONConverter().convert(self.LATEX)
        thm = next(r for r in records if r.env == "theorem")
        assert "ref42" in thm.citations

    def test_empty_latex(self):
        m = LaTeXToJSONConverter().convert_to_manifest(r"\title{Empty}")
        assert m.statements == []
        assert m.title == "Empty"
        assert m.authors == []
        assert m.abstract == ""

    def test_roundtrip_serialization(self):
        m = LaTeXToJSONConverter(source_name="test").convert_to_manifest(self.LATEX)
        restored = LatexManifest.from_json(m.to_json())
        assert restored.title == m.title
        assert len(restored.statements) == len(m.statements)
        thm = next(s for s in restored.statements if s.env == "theorem")
        assert thm.dependencies[0].name == "def:foo"
        assert thm.dependencies[0].kind == "statement"
        assert thm.proof == "Trivial."
