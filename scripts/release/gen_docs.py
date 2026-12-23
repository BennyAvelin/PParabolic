#!/usr/bin/env python3
"""Generate the public theorem and definition catalogue from shipped sources."""

from __future__ import annotations

import argparse
from collections.abc import Iterator
from functools import lru_cache
import hashlib
from html import unescape
from html.parser import HTMLParser
import json
from os.path import relpath
from pathlib import Path
import re
from string import punctuation
import sys
from typing import NamedTuple
import unicodedata
from urllib.parse import unquote, urlsplit

from private_locators import render_lean


ROOT = Path(__file__).resolve().parents[2]
API_ROOT = ROOT / "PParabolic"
INDEX = ROOT / "Audit" / "Release" / "theorems.json"
TRANSLATIONS = ROOT / "docs" / "statements.json"
REFERENCES = ROOT / "docs" / "references.json"
BIBLIOGRAPHY = ROOT / "docs" / "bibliography.json"
MANUSCRIPT_LABELS = ROOT / "docs" / "manuscript_labels.json"
OUTPUT = ROOT / "docs" / "THEOREMS.md"
OVERVIEW = ROOT / "docs" / "OVERVIEW.md"
AREA_INDEX = OUTPUT.parent / "theorems" / "README.md"
REFERENCES_PAGE = OUTPUT.with_name("REFERENCES.md")
WIENER_ARXIV = "arXiv:2610.26466"
PAPER_V1 = f"{WIENER_ARXIV}v1"
PAPER_V1_LINK = f"[{PAPER_V1}](https://arxiv.org/abs/2610.26466v1)"
FORTHCOMING_PAPER = f"Forthcoming revision of {WIENER_ARXIV}"
FORTHCOMING_REVISION = f"the forthcoming revision of {WIENER_ARXIV}"
PAPER_REFERENCE_RE = re.compile(rf"{re.escape(FORTHCOMING_PAPER)}\b|arXiv:\d{{4}}\.\d{{4,5}}(?:v\d+)?\b")
LABEL_RE = re.compile(r"\{([A-Za-z][A-Za-z0-9:-]*)\}")
NUMBERED_RE = re.compile(
    r"\b(?:Theorems?|Lemmas?|Propositions?|Corollar(?:y|ies)|Remarks?|Definitions?|"
    r"(?:Sub)*[Ss]ections?|Tables?|Appendi(?:x|ces)) [0-9A-Z]+(?:\.[0-9]+)*"
)
BIBLIOGRAPHY_KEY = r"[A-Za-z0-9][A-Za-z0-9_-]*"
CITATION_RE = re.compile(rf"\[({BIBLIOGRAPHY_KEY})(?:, [^\[\]\r\n]+)?\]")
MAIN_INTRO = (
    "These results cover boundary regularity, Perron resolutivity, geometric applications, "
    "and foundations for the evolutionary $`p`$-Laplace equation and equations with measurable coefficients."
)
MAIN_SECTIONS = (
    (
        "Wiener criteria",
        r"For $`n\geq 2`$ and $`p`$ in the Wiener exponent range, if the origin lies on the "
        "boundary of a bounded open space-time domain, it is regular exactly when the potential "
        "series is nonsummable at every positive height, or equivalently when the intrinsic series "
        "for a fixed certificate is nonsummable at every positive height. The intrinsic criterion "
        "also has a reciprocal-integer height test.",
        (
            "wienerCriterion",
            "wienerCriterion_intrinsic",
            "wienerCriterion_intrinsic_reciprocal",
            "intrinsicWienerCertificate_exists",
        ),
    ),
    (
        "Perron resolutivity",
        r"For $`n\geq 1`$ and $`p\gt 1`$, the upper and lower Perron envelopes of continuous "
        "boundary data agree throughout a nonempty bounded open space-time domain.",
        ("isResolutive",),
    ),
    (
        "Equations with measurable coefficients",
        f"The forthcoming revision of {WIENER_ARXIV} gives potential, intrinsic, and capacity-difference Wiener criteria "
        "for fields satisfying the Wiener structure assumptions. For fields satisfying the resolutivity "
        "assumptions globally or on the domain, continuous boundary data are resolutive. The capacity "
        "results establish existence, uniqueness, and characterizations of the compact potential and "
        "the real parabolic capacity.",
        (
            "Coefficient.wienerCriterion",
            "Coefficient.wienerCriterion_intrinsic",
            "Coefficient.wienerCriterion_capacityDifference",
            "Coefficient.isResolutive",
            "Coefficient.isResolutive_of_local",
            "Coefficient.existsUnique_compactPotential",
            "Coefficient.compactPotential_characterization",
            "Coefficient.existsUnique_parabolicCapacity",
            "Coefficient.parabolicCapacity_characterization",
        ),
    ),
    (
        "Geometric applications",
        "These results give regularity tests at the origin for exterior cones, Lipschitz graphs, "
        "cusps, and tubes, as well as regularity on an initial bottom. The power-domain and "
        "critical Lipschitz examples distinguish the singular and degenerate ranges.",
        (
            "Examples.exteriorCone_regular",
            "Examples.lipschitzGraph_regular_degenerate",
            "Examples.lipschitzGraph_regular_singular",
            "Examples.powerDomain_regular_iff_degenerate",
            "Examples.powerDomain_regular_iff_singular",
            "Examples.cuspDomain_regular_iff",
            "Examples.logTube_regular",
            "Examples.initialBottom_regular",
            "Examples.smallTube_regular_degenerate",
            "Examples.lipschitzCriticalDomain_not_regular",
            "Examples.lipschitzCriticalDomain_regular_singular",
        ),
    ),
    (
        "Soda-can domains",
        "These results classify regularity for soda-can cusps, construct traditional barriers, "
        "give irregular examples with barriers, and establish comparison before a prescribed time.",
        (
            "Manuscript.SodaCan.classification",
            "Manuscript.SodaCan.exists_traditionalBarrier",
            "Manuscript.SodaCan.irregular_and_has_traditionalBarrier",
            "Manuscript.SodaCan.exists_irregular_northPole",
            "Manuscript.SodaCan.comparison_before",
        ),
    ),
    (
        "Foundations",
        "These results establish Cauchy–Dirichlet uniqueness and comparison on cylinders, and "
        "identify locally bounded superparabolic functions as weak supersolutions with a unique "
        "Riesz measure. The estimates include a degenerate weak Harnack inequality, singular "
        "extinction, and singular local smoothing.",
        (
            "IsCauchyDirichletSolution.eq",
            "Supersolutions.Comparison.continuous_local_cylinder_comparison",
            "existsUnique_rieszMeasure_of_isSuperparabolic",
            "IsSuperparabolic.isWeakSupersolution_of_locally_bounded",
            "weakHarnack_degenerate_ae",
            "extinction_singular",
            "singular_local_smoothing",
        ),
    ),
)
HEADLINE_SUPPORTS = {
    "PParabolic.Boundary.Internal.Legacy.Necessity.potential_wiener_criterion":
        "PParabolic.wienerCriterion",
    "PParabolic.Boundary.Internal.Legacy.Necessity.intrinsic_wiener_criterion":
        "PParabolic.wienerCriterion_intrinsic",
}
NAME_COMPONENT = r"(?:[^\W\d][\w'₀-₉]*|«[^»\n]+»)"
LEAN_NAME = rf"{NAME_COMPONENT}(?:\.{NAME_COMPONENT})*"
NAME_RE = re.compile(LEAN_NAME)
ATTRIBUTES = r"(?:@\[[^\n]*?\]\s*)*"
DEFINITION_KINDS = {"def", "abbrev", "structure", "class"}
THEOREM_KINDS = {"theorem", "lemma"}
STRUCTURE_KINDS = {"structure", "class"}
DECL_RE = re.compile(
    rf"^\s*{ATTRIBUTES}(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|local|scoped|public)\s+)*)"
    rf"(theorem|lemma|def|abbrev|structure|class|inductive)\s+({LEAN_NAME})"
)
NAMESPACE_RE = re.compile(rf"^\s*namespace\s+({LEAN_NAME})\s*$")
SECTION_RE = re.compile(rf"^\s*{ATTRIBUTES}((?:(?:private|public|noncomputable)\s+)*)section(?:\s+({LEAN_NAME}))?\s*$")
END_RE = re.compile(rf"^\s*end(?:\s+({LEAN_NAME}))?\s*$")
IMPORT_RE = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*$")
OPEN_RE = re.compile(r"^\s*open\s+(?!scoped\b)(.+?)\s*$")
UNSUPPORTED_MATH_RE = re.compile(r"\\(?:[()\[\]]|(?:operatorname|newcommand|def)(?![A-Za-z]))")
MATH_COMPARISON_RE = re.compile(r"\\(?:lt|gt|setminus)(?=(.))")
FENCE_RE = re.compile(r"^(?P<indent> {0,3})(?P<marker>`{3,}|~{3,})(?P<info>[^\n]*)$")
QUOTE_RE = re.compile(r" {0,3}>")
LIST_ITEM_RE = re.compile(r"^(?P<indent> {0,3})(?P<marker>[-+*]|[0-9]{1,9}[.)])(?P<spacing> {1,4}|\t)(?P<rest>.*)$")
ATX_HEADING_RE = re.compile(r" {0,3}#{1,6}(?:[ \t]+|$)")
THEMATIC_BREAK_RE = re.compile(r"(?:\*[ \t]*){3,}|(?:-[ \t]*){3,}|(?:_[ \t]*){3,}")
SETEXT_HEADING_RE = re.compile(r" {0,3}(?:=+|-+)[ \t]*$")
TABLE_DELIMITER_CELL_RE = re.compile(r":?-{3,}:?")
HTML_BLOCK_TAG_RE = re.compile(
    r"(?i)^(?:address|article|aside|base|basefont|blockquote|body|caption|center|col|colgroup|dd|details|dialog|dir|div|dl|dt|fieldset|figcaption|figure|footer|form|frame|frameset|h[1-6]|head|header|hr|html|iframe|legend|li|link|main|menu|menuitem|meta|nav|noframes|ol|optgroup|option|p|param|search|section|summary|table|tbody|td|tfoot|th|thead|title|tr|track|ul)(?:[ \t/>]|$)"
)
HTML_TAG_RE = re.compile(r"(?i)^</?[A-Za-z][A-Za-z0-9-]*(?:[ \t]+[^<>]*?)?\s*/?>[ \t]*$")
INLINE_RE = re.compile(
    r"\$(?P<old_inline>[^$`\n]+)\$(?!\$)"
    r"|\\[\\`]|(?P<bare>\\?\$+)",
    re.S,
)
LEGACY_DISPLAY_RE = re.compile(r"\$\$(?P<old_display>[^$]+)\$\$(?!\$)", re.S)
OPENING_BRACKETS = "([{⟨⦃⟦⟪"
CLOSING_BRACKETS = ")]}⟩⦄⟧⟫"
BINDING_KEYWORDS = {"let", "have"}
SIGNATURE_TOKEN_RE = re.compile(
    r"«[^»]*»|(?<![\w'.])(?:let|have|where)(?![\w'.])|:=|(?m:^[ \t]*\|(?=[ \t.]))|[()\[\]{}⟨⟩⦃⦄⟦⟧⟪⟫]"
)


class MathSegment(NamedTuple):
    start: int
    end: int
    tex: str
    kind: str


def _strip_quote_prefix(line: str, levels: int | None = None) -> tuple[int, str]:
    """Strip blockquote markers, optionally stopping after a fixed depth."""
    count = 0
    while levels is None or count < levels:
        match = QUOTE_RE.match(line)
        if match is None:
            break
        line = line[match.end() :]
        if line.startswith((" ", "\t")):
            line = line[1:]
        count += 1
    return count, line


def _fence_opening(
    line: str, inherited_list: tuple[int, int] | None = None
) -> dict[str, int | str] | None:
    """Parse a GFM fenced-block opener and the container it belongs to."""
    quote_depth, content = _strip_quote_prefix(line)
    list_indent = 0
    item = LIST_ITEM_RE.match(content)
    if item is not None:
        list_indent = len(item["indent"]) + len(item["marker"]) + len(item["spacing"])
        content = item["rest"]
    elif inherited_list is not None and inherited_list[0] == quote_depth:
        indent = len(content) - len(content.lstrip(" "))
        if indent >= inherited_list[1]:
            list_indent = inherited_list[1]
            content = content[list_indent:]
    match = FENCE_RE.fullmatch(content)
    if match is None:
        return None
    marker = match["marker"]
    info = match["info"]
    if marker.startswith("`") and "`" in info:
        return None
    return {
        "quote_depth": quote_depth,
        "list_indent": list_indent,
        "indent": len(match["indent"]),
        "marker": marker,
        "info": info,
    }


def _list_context_after_line(
    line: str, inherited_list: tuple[int, int] | None
) -> tuple[int, int] | None:
    """Track the indentation of a list item for its continuation lines."""
    quote_depth, content = _strip_quote_prefix(line)
    item = LIST_ITEM_RE.match(content)
    if item is not None:
        indent = len(item["indent"]) + len(item["marker"]) + len(item["spacing"])
        return quote_depth, indent
    if inherited_list is None or inherited_list[0] != quote_depth:
        return None
    if not content.strip():
        return inherited_list
    indent = len(content) - len(content.lstrip(" "))
    return inherited_list if indent >= inherited_list[1] else None


def _fence_closing(line: str, opening: dict[str, int | str]) -> tuple[bool, bool]:
    """Return (is_closer, left_container) for a candidate fence body line."""
    quote_depth, content = _strip_quote_prefix(line)
    open_quote_depth = int(opening["quote_depth"])
    if quote_depth < open_quote_depth:
        return False, True
    if quote_depth != open_quote_depth:
        return False, False

    list_indent = int(opening["list_indent"])
    if list_indent:
        if not content.strip():
            return False, False
        indent = len(content) - len(content.lstrip(" "))
        if indent < list_indent:
            return False, True
        content = content[list_indent:]

    match = re.fullmatch(r"(?P<indent> {0,3})(?P<marker>`+|~+)[ \t]*", content)
    if match is None:
        return False, False
    marker = str(opening["marker"])
    run = match["marker"]
    return run[0] == marker[0] and len(run) >= len(marker), False


def _is_heading_line(line: str) -> bool:
    _, content = _strip_quote_prefix(line)
    item = LIST_ITEM_RE.match(content)
    if item is not None:
        content = item["rest"]
    return ATX_HEADING_RE.match(content) is not None


def _is_thematic_break_line(line: str) -> bool:
    _, content = _strip_quote_prefix(line)
    item = LIST_ITEM_RE.match(content)
    if item is not None:
        content = item["rest"]
    return THEMATIC_BREAK_RE.fullmatch(content.strip()) is not None


def _math_fence_body(body: str, opening: dict[str, int | str]) -> str:
    """Remove the Markdown container and opener indentation from math content."""
    result: list[str] = []
    quote_depth = int(opening["quote_depth"])
    list_indent = int(opening["list_indent"])
    fence_indent = int(opening["indent"])
    for line in body.splitlines(keepends=True):
        ending = "\n" if line.endswith("\n") else ""
        content = line.removesuffix(ending)
        found_quotes, _ = _strip_quote_prefix(content)
        if found_quotes >= quote_depth:
            _, content = _strip_quote_prefix(content, quote_depth)
            if list_indent:
                content = content[list_indent:] if content.startswith(" " * list_indent) else content
            spaces = len(content) - len(content.lstrip(" "))
            content = content[min(spaces, fence_indent) :]
        result.append(content + ending)
    return "".join(result)


def _is_escaped(text: str, offset: int) -> bool:
    slashes = 0
    offset -= 1
    while offset >= 0 and text[offset] == "\\":
        slashes += 1
        offset -= 1
    return slashes % 2 == 1


def _indent_columns(text: str, start_column: int = 0) -> int:
    """Return the width of leading spaces and tabs using Markdown tab stops."""
    column = start_column
    for char in text:
        if char == " ":
            column += 1
        elif char == "\t":
            column += 4 - column % 4
        else:
            break
    return column - start_column


def _strip_indent_columns(text: str, columns: int) -> str:
    """Remove a Markdown indentation width, preserving any tab overshoot."""
    column = 0
    index = 0
    while index < len(text) and text[index] in " \t" and column < columns:
        next_column = column + (1 if text[index] == " " else 4 - column % 4)
        index += 1
        if next_column > columns:
            return " " * (next_column - columns) + text[index:]
        column = next_column
    return text[index:]


def _backtick_run_end(text: str, offset: int, end: int) -> int:
    while offset < end and text[offset] == "`":
        offset += 1
    return offset


def _code_span_end(text: str, start: int, end: int) -> int | None:
    run_end = _backtick_run_end(text, start, end)
    width = run_end - start
    cursor = run_end
    while cursor < end:
        opening = text.find("`", cursor, end)
        if opening < 0:
            return None
        closing_end = _backtick_run_end(text, opening, end)
        if closing_end - opening == width:
            return closing_end
        cursor = closing_end
    return None


def _inline_math_end(text: str, start: int, end: int) -> tuple[int, str] | None:
    if (start + 1 >= end or text[start] != "$" or text[start + 1] != "`"
            or _is_escaped(text, start) or start + 2 < end and text[start + 2] == "`"):
        return None
    cursor = start + 2
    while cursor < end:
        tick = text.find("`", cursor, end)
        if tick < 0:
            return None
        if tick + 1 < end and text[tick + 1] == "$" and not _is_escaped(text, tick + 1):
            return tick + 2, text[start + 2 : tick]
        return None
    return None


def _table_cells(line: str, line_start: int) -> list[tuple[int, int]]:
    content = line.rstrip("\r\n")
    pipes = [i for i, char in enumerate(content) if char == "|" and not _is_escaped(content, i)]
    left = pipes[0] + 1 if pipes and not content[: pipes[0]].strip() else 0
    right = pipes[-1] if pipes and not content[pipes[-1] + 1 :].strip() else len(content)
    internal = [pipe for pipe in pipes if left <= pipe < right]
    boundaries = [left, *(pipe + 1 for pipe in internal), right]
    ends = [*internal, right]
    return [(line_start + cell_start, line_start + cell_end) for cell_start, cell_end in zip(boundaries, ends)]


def _has_unescaped_pipe(line: str) -> bool:
    return any(char == "|" and not _is_escaped(line, offset) for offset, char in enumerate(line))


def _table_delimiter(line: str) -> list[tuple[int, int]] | None:
    cells = _table_cells(line, 0)
    if cells and all(TABLE_DELIMITER_CELL_RE.fullmatch(line[start:end].strip()) for start, end in cells):
        return cells
    return None


def _raw_html_block_start(
    line: str, inherited_list: tuple[int, int] | None = None
) -> tuple[str, str | None] | None:
    """Return the end rule for a GFM raw HTML block starting on this line."""
    quote_depth, content = _strip_quote_prefix(line)
    item = LIST_ITEM_RE.match(content)
    if item is not None:
        content = item["rest"]
    elif inherited_list is not None and inherited_list[0] == quote_depth:
        indentation = len(content) - len(content.lstrip(" "))
        if indentation >= inherited_list[1]:
            content = content[inherited_list[1] :]
    if _indent_columns(content) > 3:
        return None
    content = content.lstrip(" ")
    if re.match(r"(?is)^<(script|pre|style|textarea)(?:\s|>)", content):
        tag = re.match(r"(?is)^<(script|pre|style|textarea)(?:\s|>)", content)
        assert tag is not None
        return "terminator", rf"</{tag.group(1)}\s*>"
    if content.startswith("<!--"):
        return "terminator", "-->"
    if content.startswith("<?"):
        return "terminator", "?>"
    if re.match(r"(?i)^<![A-Z]", content):
        return "terminator", ">"
    if content.startswith("<![CDATA["):
        return "terminator", "]]>"
    if content.startswith("<") and HTML_BLOCK_TAG_RE.match(content):
        return "blank", None
    if content.startswith("<") and HTML_TAG_RE.match(content):
        return "blank", None
    return None


def _raw_html_ranges(text: str) -> list[tuple[int, int]]:
    """Find raw HTML block lines so Markdown code spans are not applied inside them."""
    lines: list[tuple[int, int, str]] = []
    offset = 0
    for line in text.splitlines(keepends=True):
        lines.append((offset, offset + len(line), line.rstrip("\r\n")))
        offset += len(line)
    if offset < len(text):
        lines.append((offset, len(text), text[offset:]))

    ranges: list[tuple[int, int]] = []
    raw_html: tuple[str, str | None] | None = None
    active_list: tuple[int, int] | None = None
    for line_start, line_end, line in lines:
        if raw_html is not None:
            ranges.append((line_start, line_end))
            end_kind, terminator = raw_html
            if end_kind == "blank" and not line.strip():
                raw_html = None
            elif end_kind == "terminator" and terminator is not None and re.search(
                terminator, line, re.IGNORECASE
            ):
                raw_html = None
            continue
        start = _raw_html_block_start(line, active_list)
        if start is not None:
            ranges.append((line_start, line_end))
            raw_html = start
        active_list = _list_context_after_line(line, active_list)
    return ranges


def _markdown_inline_blocks(text: str) -> list[tuple[int, int]]:
    """Split Markdown inline content at block and GFM table-cell boundaries."""
    lines: list[tuple[int, int, str]] = []
    offset = 0
    for line in text.splitlines(keepends=True):
        lines.append((offset, offset + len(line), line.rstrip("\r\n")))
        offset += len(line)
    if offset < len(text):
        lines.append((offset, len(text), text[offset:]))

    table_starts: dict[int, list[tuple[int, int]]] = {}
    table_ends: dict[int, int] = {}
    raw_html_ranges = _raw_html_ranges(text)
    raw_html_lines = {
        index
        for index, (line_start, line_end, _) in enumerate(lines)
        if any(line_start < html_end and html_start < line_end
               for html_start, html_end in raw_html_ranges)
    }
    index = 0
    while index + 1 < len(lines):
        line_start, _, header = lines[index]
        _, _, delimiter = lines[index + 1]
        delimiter_cells = _table_delimiter(delimiter)
        header_cells = _table_cells(header, line_start)
        if (delimiter_cells is None or len(header_cells) != len(delimiter_cells)
                or not (_has_unescaped_pipe(header) or _has_unescaped_pipe(delimiter))):
            index += 1
            continue
        table_starts[index] = header_cells
        table_ends[index] = index + 2
        row = index + 2
        while row < len(lines):
            row_start, _, row_text = lines[row]
            if not row_text.strip() or not _has_unescaped_pipe(row_text):
                break
            table_starts[row] = _table_cells(row_text, row_start)
            table_ends[index] = row + 1
            row += 1
        index = table_ends[index]

    blocks: list[tuple[int, int]] = []
    paragraph_start: int | None = None
    previous_quote_depth: int | None = None
    previous_in_list = False
    active_list: tuple[int, int] | None = None

    def flush(end: int) -> None:
        nonlocal paragraph_start
        if paragraph_start is not None and paragraph_start < end:
            blocks.append((paragraph_start, end))
        paragraph_start = None

    index = 0
    while index < len(lines):
        line_start, line_end, content = lines[index]
        if index in raw_html_lines:
            flush(line_start)
            if line_start < line_end:
                blocks.append((line_start, line_end))
            previous_quote_depth = None
            previous_in_list = False
            index += 1
            continue
        if index in table_starts:
            flush(line_start)
            if index not in table_ends:
                blocks.extend(table_starts[index])
                index += 1
                continue
            table_end = table_ends[index]
            blocks.extend(
                cell
                for row in range(index, table_end)
                if row in table_starts
                for cell in table_starts[row]
            )
            index = table_end
            previous_quote_depth = None
            continue

        quote_depth, container_content = _strip_quote_prefix(content)
        if not content.strip():
            flush(line_start)
            previous_quote_depth = None
            previous_in_list = False
            index += 1
            continue

        item = LIST_ITEM_RE.match(container_content)
        if item is not None:
            marker_end = _indent_columns(item["indent"]) + len(item["marker"])
            list_indent = marker_end + _indent_columns(item["spacing"], marker_end)
            active_list = (quote_depth, list_indent)
            container_content = item["rest"]
            in_list = True
            is_list_item = True
        elif active_list is not None and active_list[0] == quote_depth:
            indentation = _indent_columns(container_content)
            if indentation >= active_list[1]:
                container_content = _strip_indent_columns(container_content, active_list[1])
                in_list = True
            else:
                active_list = None
                in_list = False
            is_list_item = False
        else:
            if active_list is not None and active_list[0] != quote_depth:
                active_list = None
            in_list = False
            is_list_item = False

        indentation = _indent_columns(container_content)
        if (not is_list_item and indentation >= 4 and paragraph_start is None):
            flush(line_start)
            previous_quote_depth = None
            previous_in_list = False
            index += 1
            continue

        if (paragraph_start is not None and quote_depth == previous_quote_depth
                and SETEXT_HEADING_RE.fullmatch(container_content)):
            blocks.append((paragraph_start, line_end))
            paragraph_start = None
            previous_quote_depth = None
            previous_in_list = False
            index += 1
            continue

        is_heading = _is_heading_line(content)
        is_thematic_break = _is_thematic_break_line(content)
        container_changed = (previous_quote_depth is not None
                             and (quote_depth != previous_quote_depth
                                  or previous_in_list != in_list))
        if container_changed or is_list_item or is_heading or is_thematic_break:
            flush(line_start)
            if is_heading or is_thematic_break:
                blocks.append((line_start, line_end))
                previous_quote_depth = quote_depth
                previous_in_list = in_list
                index += 1
                continue
            paragraph_start = line_start
        elif paragraph_start is None:
            paragraph_start = line_start
        previous_quote_depth = quote_depth
        previous_in_list = in_list
        index += 1

    flush(len(text))
    return blocks


def markdown_math(
    source: str, label: str, *, allow_legacy: bool = False, strict: bool = True,
    code_ranges: list[tuple[int, int]] | None = None,
) -> Iterator[MathSegment]:
    """Find math in Markdown inline blocks, skipping code spans and fences.

    With ``strict=False``, return identifiable formulas while leaving malformed
    delimiters for the renderer comparison to report.
    If given, ``code_ranges`` collects code spans and fenced blocks for link checking.
    """
    def fail(offset: int, reason: str) -> None:
        if strict:
            line = source.count("\n", 0, offset) + 1
            raise ValueError(f"{label}:{line}: {reason}")

    def inline_range(start: int, end: int) -> Iterator[MathSegment]:
        text = source[start:end]
        masked = list(text)
        found: list[MathSegment] = []
        blocks = _markdown_inline_blocks(text)
        raw_html_mask = [False] * len(text)
        for html_start, html_end in _raw_html_ranges(text):
            for position in range(html_start, html_end):
                raw_html_mask[position] = True

        for block_start, block_end in blocks:
            cursor = block_start
            while cursor < block_end:
                if text[cursor] == "$" and not _is_escaped(text, cursor):
                    candidate = _inline_math_end(text, cursor, block_end)
                    if candidate is not None:
                        candidate_end, tex = candidate
                        if not tex.strip() or "$$" in tex:
                            fail(start + cursor, "expected nonempty inline math without $$")
                        else:
                            found.append(MathSegment(start + cursor, start + candidate_end, tex, "inline"))
                            for position in range(cursor, candidate_end):
                                if text[position] not in "\r\n":
                                    masked[position] = " "
                        cursor = candidate_end
                        continue

                if (text[cursor] == "`" and not raw_html_mask[cursor]
                        and not _is_escaped(text, cursor)):
                    code_end = _code_span_end(text, cursor, block_end)
                    if code_end is not None:
                        if code_ranges is not None:
                            code_ranges.append((start + cursor, start + code_end))
                        for position in range(cursor, code_end):
                            if text[position] not in "\r\n":
                                masked[position] = " "
                        cursor = code_end
                        continue
                cursor += 1

        if allow_legacy:
            masked_text = "".join(masked)
            for match in LEGACY_DISPLAY_RE.finditer(masked_text):
                escaped_delimiter = _is_escaped(masked_text, match.start()) or _is_escaped(masked_text, match.end() - 1)
                if escaped_delimiter:
                    continue
                found.append(MathSegment(start + match.start(), start + match.end(), match["old_display"], "old_display"))
                for position in range(match.start(), match.end()):
                    if text[position] not in "\r\n":
                        masked[position] = " "

        for block_start, block_end in blocks:
            block_text = "".join(masked[block_start:block_end])
            for match in INLINE_RE.finditer(block_text):
                kind = match.lastgroup
                absolute_start = start + block_start + match.start()
                absolute_end = start + block_start + match.end()
                if kind == "old_inline":
                    escaped_delimiter = _is_escaped(block_text, match.start()) or _is_escaped(block_text, match.end() - 1)
                    if allow_legacy and not escaped_delimiter:
                        found.append(MathSegment(absolute_start, absolute_end, match[kind], kind))
                    else:
                        fail(absolute_start, "use $`…`$ for inline math and a fenced math block for display math")
                elif kind == "bare":
                    fail(absolute_start, "use $`…`$ for inline math and a fenced math block for display math")

        yield from sorted(found, key=lambda segment: segment.start)

    lines = source.splitlines(keepends=True)
    offsets: list[int] = []
    ends: list[int] = []
    offset = 0
    for line in lines:
        offsets.append(offset)
        offset += len(line)
        ends.append(offset)

    cursor = 0
    line_index = 0
    active_list: tuple[int, int] | None = None
    raw_html: tuple[str, str | None] | None = None
    while line_index < len(lines):
        line = lines[line_index].rstrip("\r\n")
        if raw_html is not None:
            end_kind, terminator = raw_html
            if end_kind == "blank" and not line.strip():
                raw_html = None
            elif end_kind == "terminator" and terminator is not None and re.search(
                terminator, line, re.IGNORECASE
            ):
                raw_html = None
            line_index += 1
            continue

        raw_html_start = _raw_html_block_start(line, active_list)
        if raw_html_start is not None:
            raw_html = raw_html_start
            active_list = _list_context_after_line(line, active_list)
            line_index += 1
            continue

        opening = _fence_opening(line, active_list)
        if opening is None:
            active_list = _list_context_after_line(line, active_list)
            line_index += 1
            continue

        active_list = (
            (int(opening["quote_depth"]), int(opening["list_indent"]))
            if int(opening["list_indent"])
            else None
        )
        opening_start = offsets[line_index]
        yield from inline_range(cursor, opening_start)
        closing_index: int | None = None
        container_exit: int | None = None
        scan_index = line_index + 1
        while scan_index < len(lines):
            is_closing, left_container = _fence_closing(
                lines[scan_index].rstrip("\r\n"), opening
            )
            if is_closing:
                closing_index = scan_index
                break
            if left_container:
                container_exit = scan_index
                break
            scan_index += 1

        if code_ranges is not None:
            if closing_index is not None:
                finish = ends[closing_index]
            else:
                finish = offsets[container_exit] if container_exit is not None else len(source)
            code_ranges.append((opening_start, finish))

        if str(opening["info"]).strip() == "math":
            if closing_index is None:
                if strict:
                    fail(opening_start, "unclosed math fence")
                    return
                if container_exit is None:
                    return
                finish_offset = offsets[container_exit]
                body = _math_fence_body(
                    source[ends[line_index] : finish_offset], opening
                )
                if not body.strip():
                    fail(opening_start, "empty math fence")
                else:
                    yield MathSegment(opening_start, finish_offset, body, "display")
                active_list = None
                cursor = finish_offset
                line_index = container_exit
                continue
            body = _math_fence_body(
                source[ends[line_index] : offsets[closing_index]], opening
            )
            if not body.strip():
                fail(opening_start, "empty math fence")
            else:
                yield MathSegment(opening_start, ends[closing_index], body, "display")

        if closing_index is not None:
            cursor = ends[closing_index]
            line_index = closing_index + 1
        elif container_exit is not None:
            active_list = None
            cursor = offsets[container_exit]
            line_index = container_exit
        else:
            return

    yield from inline_range(cursor, len(source))


def github_math(source: str, label: str) -> str:
    pieces = []
    cursor = 0
    for segment in markdown_math(source, label, allow_legacy=True):
        if segment.kind == "old_inline":
            pieces.extend((source[cursor:segment.start], f"$`{segment.tex}`$"))
            cursor = segment.end
        elif segment.kind == "old_display":
            line_start = source.rfind("\n", 0, segment.start) + 1
            prefix = source[line_start:segment.start]
            indent = prefix if not prefix.strip() else ""
            block = ["```math", *segment.tex.strip().split("\n"), "```"]
            before = source[cursor:segment.start].rstrip(" \t\n")
            # Keep the indentation of the following Markdown line.
            padding = re.match(r"(?:[ \t]*\n)+|[ \t]*", source[segment.end:])
            cursor = segment.end + padding.end()
            pieces.extend((before, "\n\n" if before else "", "\n".join(indent + line for line in block)))
            if cursor < len(source):
                pieces.append("\n\n")
    pieces.append(source[cursor:])
    return "".join(pieces)


def mask_comments_and_strings(source: str) -> str:
    """Replace comments and strings by spaces while preserving offsets and lines."""
    out = list(source)
    i = 0
    depth = 0
    in_string = False
    escaped = False
    line_comment = False
    while i < len(source):
        ch = source[i]
        nxt = source[i + 1] if i + 1 < len(source) else ""
        if line_comment:
            if ch == "\n":
                line_comment = False
            else:
                out[i] = " "
            i += 1
        elif depth:
            if source.startswith("/-", i):
                out[i] = out[i + 1] = " "
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                out[i] = out[i + 1] = " "
                depth -= 1
                i += 2
            else:
                if ch != "\n":
                    out[i] = " "
                i += 1
        elif in_string:
            if ch != "\n":
                out[i] = " "
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            i += 1
        elif source.startswith("--", i):
            out[i] = out[i + 1] = " "
            line_comment = True
            i += 2
        elif source.startswith("/-", i):
            out[i] = out[i + 1] = " "
            depth = 1
            i += 2
        elif ch == '"':
            out[i] = " "
            in_string = True
            i += 1
        else:
            i += 1
    if depth:
        raise ValueError("unterminated Lean block comment")
    if in_string:
        raise ValueError("unterminated Lean string")
    return "".join(out)


def qualify(namespace: str, name: str) -> str:
    if name.startswith("_root_."):
        return name.removeprefix("_root_.")
    return f"{namespace}.{name}" if namespace else name


def preceding_docstring(source: str, declaration_line_start: int) -> str:
    """Return the nearest standalone Lean doc comment before a declaration."""
    prefix = source[:declaration_line_start]
    comments = list(re.finditer(r"/--.*?-/", prefix, re.S))
    if not comments:
        return ""
    match = comments[-1]
    between = prefix[match.end() :]
    # Attributes may appear on their own lines after the doc comment.
    between = re.sub(r"(?m)^\s*@\[[^\n]*\]\s*$", "", between)
    if mask_comments_and_strings(between).strip():
        return ""
    return match.group(0)


def signature_assignments(masked: str, start: int, end: int, *, definition: bool = False) -> Iterator[tuple[str, int]]:
    """Classify local bindings, their values, and unbound top-level assignments."""
    pending = [0]
    for match in SIGNATURE_TOKEN_RE.finditer(masked, start, end):
        token = match.group()
        if token in OPENING_BRACKETS:
            pending.append(0)
        elif token in CLOSING_BRACKETS:
            if len(pending) > 1:
                pending.pop()
        elif token in BINDING_KEYWORDS:
            pending[-1] += 1
            yield "binding", match.start()
        elif token == ":=":
            if pending[-1]:
                pending[-1] -= 1
                yield "value", match.start()
            elif len(pending) == 1:
                # Structure literals, named arguments, and binder defaults are
                # bracketed. A lambda itself separates binders from its body with `=>`.
                yield "outer", match.start()
        elif definition and len(pending) == 1 and (token == "where" or token.lstrip() == "|"):
            yield "outer", match.start()


def find_signature_end(source: str, masked: str, start: int, kind: str, next_start: int) -> int:
    if kind in STRUCTURE_KINDS:
        # A structure's declaration consists of its header and its indented fields.
        lines = masked.splitlines(keepends=True)
        offsets: list[int] = []
        pos = 0
        for line in lines:
            offsets.append(pos)
            pos += len(line)
        line_index = max(i for i, offset in enumerate(offsets) if offset <= start)
        start_indent = len(lines[line_index]) - len(lines[line_index].lstrip(" \t"))
        end = next_start
        for i in range(line_index + 1, len(lines)):
            line = lines[i]
            stripped = line.strip()
            if not stripped:
                continue
            indent = len(line) - len(line.lstrip(" \t"))
            if indent <= start_indent:
                end = offsets[i]
                break
        else:
            end = len(source)
        return len(masked[:end].rstrip())

    # Frozen anchors also put `:=` before their proof-region marker.
    for assignment, offset in signature_assignments(masked, start, next_start, definition=kind in DEFINITION_KINDS):
        if assignment == "outer":
            return len(source[:offset].rstrip())
    raise ValueError(f"no body delimiter found for declaration at source offset {start}")


def validate_signature(source: str, masked: str, start: int, end: int, next_start: int,
                       kind: str, name: str) -> None:
    last_line_start = source.rfind("\n", start, end) + 1
    first_token = SIGNATURE_TOKEN_RE.match(masked[max(start, last_line_start):end].lstrip())
    if (first_token and first_token.group() in BINDING_KEYWORDS) or source[start:end].endswith(":="):
        raise ValueError(f"signature ends with an incomplete binding: {name}")
    bindings = values = 0
    for assignment, _ in signature_assignments(masked, start, end, definition=kind in DEFINITION_KINDS):
        if kind not in STRUCTURE_KINDS and assignment == "outer":
            raise ValueError(f"signature includes its body assignment: {name}")
        bindings += assignment == "binding"
        values += assignment == "value"
    if bindings != values:
        raise ValueError(f"signature has {bindings} let/have bindings and {values} assigned values: {name}")
    if kind not in STRUCTURE_KINDS:
        following = masked[end:next_start].lstrip()
        delimiters = (":=", "|", "where") if kind in DEFINITION_KINDS else (":=",)
        if not following.startswith(delimiters):
            raise ValueError(f"signature is not followed by its body delimiter: {name}")


@lru_cache(maxsize=32)
def source_text(path: Path) -> tuple[str, str]:
    source = path.read_text(encoding="utf-8")
    return source, mask_comments_and_strings(source)


def scan_module(path: Path) -> tuple[list[dict[str, object]], tuple[str, ...]]:
    source, masked = source_text(path)
    module = path.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
    is_modular = bool(re.match(r"\A\s*module\s*(?:\n|$)", masked))
    # A namespace or section inherits its parent's opens and implicit visibility.
    scopes = [("", "", (), not is_modular)]
    starts: list[dict[str, object]] = []
    imports: list[str] = []
    offset = 0
    for line_number, line in enumerate(masked.splitlines(keepends=True), 1):
        plain = line.rstrip("\r\n")
        label, namespace, opens, public = scopes[-1]
        if match := IMPORT_RE.fullmatch(plain):
            imports.extend(match.group(1).split())
        elif match := NAMESPACE_RE.fullmatch(plain):
            label = match.group(1)
            scopes.append((label, qualify(namespace, label), opens, public))
        elif match := SECTION_RE.fullmatch(plain):
            mods = match.group(1).split()
            scopes.append((match.group(2) or "", namespace, opens,
                           (public or "public" in mods) and "private" not in mods))
        elif match := END_RE.fullmatch(plain):
            end_label = match.group(1)
            if len(scopes) > 1 and (end_label is None or label == end_label or label.endswith(f".{end_label}")):
                scopes.pop()
        elif match := OPEN_RE.fullmatch(plain):
            opens += ((namespace, match.group(1)),)
            scopes[-1] = (label, namespace, opens, public)
        elif match := DECL_RE.match(plain):
            mods = match["mods"].split()
            line_start = offset + (len(plain) - len(plain.lstrip(" \t")))
            if starts:
                starts[-1]["next_start"] = line_start
            starts.append({
                "kind": match.group(2),
                "name": qualify(namespace, match.group(3)).replace("«", "").replace("»", ""),
                "namespace": namespace,
                "opens": opens,
                "public": (public or "public" in mods) and not {"private", "local"}.intersection(mods),
                "offset": line_start,
                "name_end": offset + match.end(3),
                "next_start": len(source),
                "line_start": offset,
                "line": line_number,
                "module": module,
                "source_path": path.relative_to(ROOT).as_posix(),
            })
        offset += len(line)
    return starts, tuple(imports)


def read_declaration(declaration: dict[str, object]) -> dict[str, object]:
    if "statement" in declaration:
        return declaration
    source, masked = source_text(ROOT / str(declaration["source_path"]))
    start = int(declaration["offset"])
    next_start = int(declaration["next_start"])
    kind, name = str(declaration["kind"]), str(declaration["name"])
    end = find_signature_end(source, masked, start, kind, next_start)
    validate_signature(source, masked, start, end, next_start, kind, name)
    declaration["statement"] = source[start:end].strip()
    declaration["signature_code"] = masked[int(declaration["name_end"]):end]
    declaration["docstring"] = preceding_docstring(source, int(declaration["line_start"]))
    return declaration


def is_internal(name: str) -> bool:
    return "Internal" in name.split(".")


def namespace_prefixes(namespace: str) -> Iterator[str]:
    while namespace:
        yield namespace
        namespace = namespace.rpartition(".")[0]
    yield ""


def referenced_definitions(
    catalogue: dict[str, dict[str, object]],
    declarations: dict[str, list[dict[str, object]]],
    imports: dict[str, tuple[str, ...]],
) -> Iterator[tuple[str, dict[str, object]]]:
    @lru_cache(maxsize=None)
    def import_closure(module: str) -> frozenset[str]:
        return frozenset({module}).union(*(import_closure(dep) for dep in imports.get(module, ())))

    namespaces = {prefix for name in declarations for prefix in namespace_prefixes(name.rpartition(".")[0])}
    fields: dict[str, list[dict[str, object]]] = {}
    for name, matches in declarations.items():
        namespace, _, member = name.rpartition(".")
        if not any(d["kind"] in DEFINITION_KINDS | {"inductive"} for d in declarations.get(namespace, [])):
            continue
        for decl in matches:
            if decl["public"] and decl["kind"] in DEFINITION_KINDS and not is_internal(name):
                fields.setdefault(member, []).append(decl)
    for theorem_name, theorem in catalogue.items():
        if theorem["kind"] not in THEOREM_KINDS:
            continue
        module = str(theorem["module"])
        available = import_closure(module)
        prefixes = tuple(namespace_prefixes(str(theorem["namespace"])))
        opened = []
        for namespace, command in theorem["opens"]:
            for target in command.split():
                resolved = next((qualify(prefix, target) for prefix in namespace_prefixes(namespace)
                                 if qualify(prefix, target) in namespaces), None)
                if resolved:
                    opened.append(resolved)

        signature = str(theorem["signature_code"])
        for match in NAME_RE.finditer(signature):
            token = match.group().replace("«", "").replace("»", "")
            dot_notation = match.start() > 0 and signature[match.start() - 1] == "."
            for name in dict.fromkeys(qualify(prefix, token) for prefix in (*prefixes, *opened)):
                if dot_notation:
                    break
                found = [decl for decl in declarations.get(name, [])
                         if decl["module"] in available and (decl["public"] or decl["module"] == module)]
                if found:
                    if len(found) != 1:
                        raise ValueError(f"ambiguous declaration {name} in the statement of {theorem['name']}")
                    decl = found[0]
                    if decl["public"] and decl["kind"] in DEFINITION_KINDS and not is_internal(name):
                        yield theorem_name, decl
                    break
            else:
                if "." not in token:
                    continue
                dot_notation = True
                token = token.split(".", 1)[1]
            if dot_notation:
                for member in token.split("."):
                    found = [decl for decl in fields.get(member, []) if decl["module"] in available]
                    if len(found) == 1:
                        yield theorem_name, found[0]


def load_catalogue() -> tuple[dict[str, dict[str, object]], list[dict[str, object]], dict[str, set[str]]]:
    modules: dict[str, list[dict[str, object]]] = {}
    imports: dict[str, tuple[str, ...]] = {}
    all_declarations: dict[str, list[dict[str, object]]] = {}
    api_declarations: dict[str, dict[str, object]] = {}
    for path in sorted([ROOT / "PParabolic.lean", *API_ROOT.rglob("*.lean")]):
        module = path.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".")
        starts, imports[module] = scan_module(path)
        modules[module] = starts
        for declaration in starts:
            name = str(declaration["name"])
            all_declarations.setdefault(name, []).append(declaration)
            if (path.parent.name != "API" or not declaration["public"] or is_internal(name)
                    or declaration["kind"] == "inductive"):
                continue
            if name in api_declarations:
                raise ValueError(f"public API name occurs more than once: {name}")
            api_declarations[name] = read_declaration(declaration)

    index = json.loads(INDEX.read_text(encoding="utf-8"))
    if not isinstance(index, dict) or index.get("schema_version") != 1 or not isinstance(index.get("statements"), list):
        raise ValueError("Audit/Release/theorems.json has an unsupported schema")
    audit_rows: list[dict[str, object]] = index["statements"]
    for row in audit_rows:
        module = row.get("module")
        name = row.get("lean_name")
        if not isinstance(module, str) or not isinstance(name, str):
            raise ValueError("invalid theorem index row")
        found = [d for d in modules.get(module, []) if d["name"] == name and d["public"]]
        if len(found) != 1:
            raise ValueError(f"indexed name must occur exactly once in its source: {name} ({len(found)} matches)")
        row["declaration"] = read_declaration(found[0])

    # Comparator configurations may pin definitions used to state their targets.
    comparator_dir = ROOT / "Audit"
    for config_path in sorted(comparator_dir.glob("*/comparator.json")):
        config = json.loads(config_path.read_text(encoding="utf-8"))
        definition_names = config.get("definition_names", []) if isinstance(config, dict) else []
        if not isinstance(definition_names, list) or any(not isinstance(name, str) for name in definition_names):
            raise ValueError(f"{config_path.relative_to(ROOT)}: definition_names must be a list of Lean names")
        for name in definition_names:
            found = [d for d in all_declarations.get(name, []) if d["public"] and d["kind"] in DEFINITION_KINDS]
            if len(found) != 1:
                raise ValueError(f"comparator definition name must resolve exactly once: {name} ({len(found)} matches)")
            if is_internal(name):
                continue
            declaration = read_declaration(found[0])
            if name in api_declarations and api_declarations[name]["statement"] != declaration["statement"]:
                raise ValueError(f"API and comparator source disagree on declaration text for {name}")
            api_declarations[name] = declaration

    # The generated catalogue includes all non-Internal public API declarations and
    # every indexed audit statement. An explicit theorem-index entry takes precedence
    # over the Internal exclusion used for everything else.
    catalogue = dict(api_declarations)
    for row in audit_rows:
        name = str(row["lean_name"])
        declaration = row["declaration"]
        if name in catalogue and catalogue[name]["statement"] != declaration["statement"]:
            raise ValueError(f"API and audit source disagree on declaration text for {name}")
        catalogue[name] = declaration
    missing_indexed = sorted(str(row["lean_name"]) for row in audit_rows if str(row["lean_name"]) not in catalogue)
    if missing_indexed:
        raise ValueError(f"theorem index entries missing from catalogue: {', '.join(missing_indexed[:12])}")
    definitions_used: dict[str, set[str]] = {}
    for theorem, declaration in list(referenced_definitions(catalogue, all_declarations, imports)):
        name = str(declaration["name"])
        definitions_used.setdefault(theorem, set()).add(name)
        if name not in catalogue:
            catalogue[name] = read_declaration(declaration)
    return catalogue, audit_rows, definitions_used


def read_translations(catalogue: dict[str, dict[str, object]]) -> dict[str, str]:
    raw = json.loads(TRANSLATIONS.read_text(encoding="utf-8"))
    if not isinstance(raw, dict) or raw.get("schema_version") != 1 or not isinstance(raw.get("statements"), dict):
        raise ValueError("docs/statements.json must contain schema_version 1 and a statements object")
    translations = raw["statements"]
    if any(not isinstance(name, str) or not isinstance(value, str) or not value.strip() for name, value in translations.items()):
        raise ValueError("every translation must map a Lean name to nonempty Markdown text")
    missing = sorted(set(catalogue) - set(translations))
    extra = sorted(set(translations) - set(catalogue))
    if missing or extra:
        details = []
        if missing:
            details.append(f"missing translations ({len(missing)}): {', '.join(missing[:12])}")
        if extra:
            details.append(f"unknown translations ({len(extra)}): {', '.join(extra[:12])}")
        raise ValueError("; ".join(details))
    for name, value in translations.items():
        for line_number, line in enumerate(value.split("\n"), start=1):
            location = f"docs/statements.json: {name}, statement line {line_number}"
            if any(unicodedata.category(char) == "Cc" for char in line):
                raise ValueError(f"{location}: control character")
            if match := UNSUPPORTED_MATH_RE.search(line):
                raise ValueError(f"{location}: unsupported math syntax {match.group()!r}")
            for match in MATH_COMPARISON_RE.finditer(line):
                if match.group(1).isalpha():
                    raise ValueError(f"{location}: {match.group()!r} must be separated from the next letter")
    return translations


def status_for(name: str, rows: list[dict[str, object]]) -> str:
    matches = [row for row in rows if row["lean_name"] == name]
    if not matches:
        return "Not listed in the release axiom audit or comparator index."
    row = matches[0]
    group = row.get("comparator_group")
    audited = "included in the release axiom audit"
    if isinstance(group, str):
        return f"Comparator group: `{group}`; {audited}."
    return f"Axiom-audited; no comparator group is listed."


def topic_for(declaration: dict[str, object]) -> str:
    module = str(declaration["source_path"])
    area_overrides = {
        "PParabolic/Manuscript/SodaCan/Classification.lean": "Examples",
        "PParabolic/Manuscript/SodaCan/TraditionalBarrier.lean": "Boundary",
        "PParabolic/Manuscript/SodaCan/OneBarrier.lean": "Examples",
        "PParabolic/Manuscript/SodaCan/NorthPole.lean": "Examples",
        "PParabolic/Manuscript/SodaCan/Comparison.lean": "Comparison",
    }
    if module in area_overrides:
        return area_overrides[module]
    parts = Path(module).parts
    return parts[1] if len(parts) > 1 and parts[0] == "PParabolic" else "Release audit"


def anchor_for(name: str) -> str:
    slug = re.sub(r"[^a-z0-9]+", "-", name.lower()).strip("-")
    suffix = hashlib.sha256(name.encode("utf-8")).hexdigest()[:8]
    return f"theorem-{slug}-{suffix}"


def area_page(area: str) -> Path:
    return AREA_INDEX.with_name(f"{area}.md")


def declaration_link(name: str, declaration: dict[str, object], page: Path) -> str:
    target = relpath(area_page(topic_for(declaration)), page.parent)
    return f"[`{name}`]({target}#{anchor_for(name)})"


def read_references(catalogue: dict[str, dict[str, object]]) -> tuple[dict[str, str], dict[str, str]]:
    raw = json.loads(REFERENCES.read_text(encoding="utf-8"))
    if (not isinstance(raw, dict) or raw.get("schema_version") != 1 or raw.get("paper") != PAPER_V1
            or not isinstance(raw.get("references"), dict)):
        raise ValueError(f"docs/references.json must contain schema_version 1, paper {PAPER_V1}, and a references object")
    bibliography = json.loads(BIBLIOGRAPHY.read_text(encoding="utf-8"))
    if not isinstance(bibliography, dict) or any(
        not re.fullmatch(BIBLIOGRAPHY_KEY, key) or not isinstance(text, str) or not text.strip()
        for key, text in bibliography.items()
    ):
        raise ValueError("docs/bibliography.json must map bibliography keys to nonempty Markdown entries")

    labels = read_manuscript_labels()
    references = {}
    used_keys: set[str] = set()
    for name, text in raw["references"].items():
        if not isinstance(text, str):
            raise ValueError(f"docs/references.json: {name} must have a nonempty one-line reference")
        check_label_references(name, text, labels)
        references[name] = LABEL_RE.sub(lambda match: labels[match[1]], text)
    for name, text in references.items():
        if catalogue.get(name, {}).get("kind") not in THEOREM_KINDS:
            raise ValueError(f"docs/references.json: {name} is not a catalogued theorem")
        if not isinstance(text, str) or not text.strip() or text.splitlines() != [text]:
            raise ValueError(f"docs/references.json: {name} must have a nonempty one-line reference")
        keys = {match[1] for match in CITATION_RE.finditer(text)}
        unmatched = CITATION_RE.sub("", text)
        if "[" in unmatched or "]" in unmatched:
            raise ValueError(f"docs/references.json: {name} has a malformed bracketed citation")
        if unknown := sorted(keys - bibliography.keys()):
            raise ValueError(f"docs/references.json: {name} cites unknown bibliography keys: {', '.join(unknown)}")
        used_keys.update(keys)
    if unused := sorted(bibliography.keys() - used_keys):
        raise ValueError(f"docs/bibliography.json: unused bibliography keys: {', '.join(unused)}")
    return references, bibliography


def read_manuscript_labels() -> dict[str, str]:
    raw = json.loads(MANUSCRIPT_LABELS.read_text(encoding="utf-8"))
    if (not isinstance(raw, dict) or raw.get("schema_version") != 1 or raw.get("paper") != FORTHCOMING_PAPER
            or not isinstance(raw.get("labels"), dict)):
        raise ValueError(
            f"docs/manuscript_labels.json must contain schema_version 1, paper {FORTHCOMING_PAPER}, and labels"
        )
    return raw["labels"]


def check_label_references(name: str, text: str, labels: dict[str, str]) -> None:
    """Use label lookups for the forthcoming revision and direct locators for posted papers."""
    unbracketed = CITATION_RE.sub(lambda match: " " * len(match[0]), text)
    owner = None
    start = 0
    for paper in [*PAPER_REFERENCE_RE.finditer(unbracketed), None]:
        end = paper.start() if paper else len(unbracketed)
        if owner == FORTHCOMING_PAPER and (numbered := NUMBERED_RE.search(unbracketed, start, end)):
            raise ValueError(
                f"docs/references.json: {name} cites {FORTHCOMING_PAPER} by number ({numbered[0]!r}); use a {{label}}"
            )
        for label in LABEL_RE.finditer(text, start, end):
            if owner != FORTHCOMING_PAPER:
                raise ValueError(f"docs/references.json: {name} must cite {FORTHCOMING_PAPER} for label {label[1]}")
            if label[1] not in labels:
                raise ValueError(f"docs/references.json: {name} cites unknown manuscript label {label[1]}")
        if paper:
            owner, start = paper[0], paper.end()
            if owner.startswith(WIENER_ARXIV) and owner != PAPER_V1:
                raise ValueError(f"docs/references.json: {name} must cite {PAPER_V1} or {FORTHCOMING_PAPER}")


def reference_line(text: str, page: Path) -> str:
    target = relpath(REFERENCES_PAGE, page.parent)
    # Keep the original brackets visible in the link label.
    linked = CITATION_RE.sub(lambda match: rf"[\[{match[0][1:-1]}\]]({target}#ref-{match[1].lower()})", text)
    linked = PAPER_REFERENCE_RE.sub(lambda match: PAPER_V1_LINK if match[0] == PAPER_V1 else match[0], linked)
    return f"**Reference:** {linked}"


def prose_label_pattern(labels: dict[str, str]) -> re.Pattern[str]:
    """Match label citations in prose, including an explicit paper when present."""
    keys = "|".join(re.escape(key) for key in labels) or r"(?!)"
    label = rf"(?<![\w:-])`?(?:{keys})(?![\w:-])`?"
    paper = rf"(?i:{PAPER_REFERENCE_RE.pattern})"
    # Explicit manuscript citations can include labels outside the reference table.
    manuscript = r"(?P<manuscript>\b[Mm]anuscript)(?P<explicit_label>,\s*`?[A-Za-z][\w-]*:[\w:-]+`?)"
    return re.compile(
        rf"{manuscript}|(?:(?P<paper>{paper}),\s*)?"
        rf"(?P<labels>{label}(?:(?:,\s*(?:and\s+)?|\s+and\s+){label})*)"
    )


def attribute_prose_labels(match: re.Match[str]) -> str:
    if match["paper"]:
        return match[0]
    if match["manuscript"]:
        return f"{FORTHCOMING_REVISION}{match['explicit_label']}"
    return f"{match['labels']} (in {FORTHCOMING_REVISION})"


def render(
    catalogue: dict[str, dict[str, object]], rows: list[dict[str, object]],
    translations: dict[str, str], definitions_used: dict[str, set[str]],
    references: dict[str, str], bibliography: dict[str, str],
) -> dict[Path, str]:
    anchors = [anchor_for(name) for name in catalogue]
    if len(anchors) != len(set(anchors)):
        raise ValueError("catalogue names produce duplicate Markdown anchors")
    audit_names = {str(row["lean_name"]): row for row in rows}
    prose_labels = prose_label_pattern(read_manuscript_labels())
    grouped: dict[str, list[str]] = {
        path.name: [] for path in API_ROOT.iterdir() if path.is_dir() and not path.name.startswith(".")
    }
    for name, declaration in catalogue.items():
        grouped.setdefault(topic_for(declaration), []).append(name)

    for child, parent in HEADLINE_SUPPORTS.items():
        if child not in catalogue or parent not in catalogue:
            raise ValueError(f"headline catalogue relationship is missing: {child} -> {parent}")

    def entry(name: str, page: Path, *, main: bool = False) -> list[str]:
        declaration = catalogue[name]
        source_path = str(declaration["source_path"])
        source_link = relpath(ROOT / source_path, page.parent)
        lines = [
            f'<a id="{anchor_for(name)}"></a>',
            f"### `{name}`",
            "",
            f"**Audit status:** {status_for(name, rows)}",
            "",
            f"**Source:** [`{source_path}`]({source_link}#L{declaration['line']})",
            "",
        ]
        if name in references:
            lines.extend([reference_line(references[name], page), ""])
        if main:
            lines.extend([f"**Area entry:** {declaration_link(name, declaration, page)}", ""])
        docstring = render_lean(str(declaration.get("docstring", "")), name)[3:-2].strip()
        if docstring:
            lines.extend(["**Docstring**", "", prose_labels.sub(attribute_prose_labels, docstring), ""])
        if name in HEADLINE_SUPPORTS:
            parent = HEADLINE_SUPPORTS[name]
            lines.extend([f"**Corresponding public theorem:** {declaration_link(parent, catalogue[parent], page)}.", ""])
        if main:
            lines.extend(["**Plain-language statement**", ""])
        prose = prose_labels.sub(attribute_prose_labels, translations[name])
        lines.extend([github_math(prose, f"docs/statements.json: {name}"), ""])
        # The catalogue has already checked the raw source declaration. Only
        # comment text is filtered for the public display.
        lines.extend(["```lean", render_lean(str(declaration["statement"]), name), "```", ""])
        if main:
            links = [declaration_link(definition, catalogue[definition], page)
                     for definition in sorted(definitions_used.get(name, ()))]
            lines.extend([f"**Definitions used:** {', '.join(links) if links else 'None catalogued.'}", ""])
        return lines

    main_lines = [
        "# Main results", "", MAIN_INTRO, "",
        "[Theorem and definition catalogue by area](theorems/README.md) · [Package overview](OVERVIEW.md) "
        "· [References](REFERENCES.md)", "",
        "The **Reference** line states where the result is proved in the paper or how the paper attributes it.", "",
    ]
    main_names: set[str] = set()
    for heading, prose, names in MAIN_SECTIONS:
        main_lines.extend([f"## {heading}", "", prose, ""])
        for suffix in names:
            name = f"PParabolic.{suffix}"
            if name in main_names or catalogue.get(name, {}).get("kind") not in THEOREM_KINDS:
                raise ValueError(f"missing or duplicate main result: {name}")
            main_names.add(name)
            main_lines.extend(entry(name, OUTPUT, main=True))

    index_lines = [
        "# Theorem and definition catalogue", "",
        "This catalogue includes non-Internal public `API/` declarations, every entry in the release "
        "theorem index, and public definitions used in their statements.",
        "An indexed result is included even when its declaration is in an `Internal` namespace.",
        "Each source link points to the declaration in the checked-in Lean source.",
        "",
        f"The catalogue contains {len(catalogue)} declarations.",
        "",
        "[Main results](../THEOREMS.md) · [Package overview](../OVERVIEW.md) · [References](../REFERENCES.md)", "",
    ]
    references_lines = [
        "# References", "",
        "## Manuscript", "",
        "B. Avelin and M. Parviainen, *Wiener's criterion and resolutivity for the $`p`$-parabolic equation*, "
        f"{PAPER_V1_LINK}.", "",
        f"References marked “{FORTHCOMING_PAPER}” use the forthcoming revision's numbering, including "
        "the coefficient results.", "",
    ]
    for key, text in sorted(bibliography.items()):
        references_lines.extend([f'<a id="ref-{key.lower()}"></a>', f"## {key}", "", text, ""])
    pages = {OUTPUT: main_lines, AREA_INDEX: index_lines, REFERENCES_PAGE: references_lines}
    for area, names in sorted(grouped.items()):
        page = area_page(area)
        if page in pages:
            raise ValueError(f"duplicate catalogue page: {page.relative_to(ROOT)}")
        count = len(names)
        index_lines.append(f"- [{area}]({page.name}) ({count} {'entry' if count == 1 else 'entries'})")
        area_lines = [
            f"# {area}", "",
            "[Main results](../THEOREMS.md) · [Catalogue by area](README.md) · [Package overview](../OVERVIEW.md)", "",
        ]
        names.sort(key=lambda name: (
            0 if audit_names.get(name, {}).get("kind") in {"headline_api", "axiom_audit_only"} else 1,
            name,
        ))
        theorems = [name for name in names if catalogue[name]["kind"] in THEOREM_KINDS]
        definitions = [name for name in names if catalogue[name]["kind"] not in THEOREM_KINDS]
        for heading, section in (("Theorems", theorems), ("Definitions", definitions)):
            if section:
                area_lines.extend([f"## {heading}", ""])
            for name in section:
                area_lines.extend(entry(name, page))
        if not names:
            area_lines.extend(["0 catalogue entries.", ""])
        pages[page] = area_lines

    return {path: "\n".join(lines).rstrip() + "\n" for path, lines in pages.items()}


def markdown_pages() -> Iterator[Path]:
    yield ROOT / "README.md"
    yield from sorted(OUTPUT.parent.rglob("*.md"))


def validate_overview(catalogue: dict[str, dict[str, object]], text: str) -> None:
    # Check every fully qualified PParabolic name written as code. A name may be
    # either a catalogue declaration or an importable Lean module.
    for name in set(re.findall(r"`(PParabolic(?:\.[A-Za-z_][\w]*)*)`", text)):
        module_file = ROOT / "PParabolic.lean" if name == "PParabolic.lean" else ROOT.joinpath(*name.split(".")).with_suffix(".lean")
        if name not in catalogue and not module_file.is_file():
            raise ValueError(f"docs/OVERVIEW.md names no declaration or module: {name}")
    if re.search(r"\bPParabolic\.Internal(?:\.|\b)", text):
        raise ValueError("docs/OVERVIEW.md must not expose an Internal namespace name")


REFERENCE_LABEL = r"\[(?P<id>(?:\\[^\r\n]|[^\[\]\\\r\n])+)\]"
REFERENCE_DEFINITION_RE = re.compile(rf"^ {{0,3}}{REFERENCE_LABEL}:[ \t]*(?:\r?\n[ \t]*)?", re.M)
REFERENCE_LABEL_RE = re.compile(REFERENCE_LABEL)
LINK_TITLE = r"""(?:[ \t\r\n]+(?:"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\((?:\\.|[^()\\])*\)))?"""
REFERENCE_END_RE = re.compile(rf"{LINK_TITLE}[ \t]*\r?$", re.M)
INLINE_LINK_END_RE = re.compile(rf"{LINK_TITLE}\s*\)")
ANGLE_DESTINATION_RE = re.compile(r"<((?:\\[^\r\n]|[^<>\\\r\n])*)>")
WHITESPACE_RE = re.compile(r"\s*")
MARKDOWN_ESCAPE_RE = re.compile(r"\\([" + re.escape(punctuation) + "])")
LINK_BRACKET_RE = re.compile(r"[\[\]]")
MARKDOWN_HEADING_RE = re.compile(r"^ {0,3}#{1,6}[ \t](.*)$", re.M)
HTML_COMMENT_RE = re.compile(r"<!--.*?(?:-->|\Z)", re.S)
SOURCE_LINE_RE = re.compile(r"L([1-9][0-9]*)(?:-L([1-9][0-9]*))?")


class HTMLLinks(HTMLParser):
    def __init__(self, label: str) -> None:
        super().__init__()
        self.label = label
        self.links: list[tuple[str, str]] = []
        self.anchors: set[str] = set()
        self.href: str | None = None
        self.link_label: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        if tag != "a":
            return
        self.handle_endtag(tag)
        for anchor in {value for key, value in attrs if key in {"id", "name"} and value}:
            if anchor in self.anchors:
                raise ValueError(f"{self.label}: duplicate anchor #{anchor}")
            self.anchors.add(anchor)
        self.href = dict(attrs).get("href")

    def handle_data(self, data: str) -> None:
        if self.href is not None:
            self.link_label.append(data)

    def handle_endtag(self, tag: str) -> None:
        if tag == "a" and self.href is not None:
            self.links.append(("".join(self.link_label).strip(), self.href))
            self.href = None
            self.link_label.clear()


def link_destination(text: str, start: int, end: int) -> tuple[str, int] | None:
    angle = ANGLE_DESTINATION_RE.match(text, start, end)
    if angle is not None:
        return angle[1], angle.end()
    cursor = start
    depth = 0
    while cursor < end:
        char = text[cursor]
        if char.isspace() or (char in "<>" and not _is_escaped(text, cursor)):
            break
        if char in "()" and not _is_escaped(text, cursor):
            if char == ")" and depth == 0:
                break
            depth += 1 if char == "(" else -1
        cursor += 1
    if depth == 0:
        return text[start:cursor], cursor
    return None


def reference_key(label: str) -> str:
    return " ".join(label.split()).casefold()


def inline_markdown_links(text: str, source: str, references: dict[str, str]) -> Iterator[tuple[str, str]]:
    for start, end in _markdown_inline_blocks(text):
        brackets: dict[int, int] = {}
        openings: list[int] = []
        for token in LINK_BRACKET_RE.finditer(text, start, end):
            position = token.start()
            if _is_escaped(text, position):
                continue
            if token[0] == "[":
                openings.append(position)
            elif openings:
                brackets[openings.pop()] = position

        cursor = start
        for opening in sorted(brackets):
            if opening < cursor:
                continue
            closing = brackets[opening]
            label = source[opening + 1:closing]
            after_label = closing + 1
            if text.startswith("(", after_label, end):
                destination_start = WHITESPACE_RE.match(text, after_label + 1, end).end()
                destination = link_destination(text, destination_start, end)
                if destination is not None:
                    url, url_end = destination
                    tail = INLINE_LINK_END_RE.match(text, url_end, end)
                    if tail is not None:
                        yield label, url
                        cursor = tail.end()
                        continue
            reference_end = brackets.get(after_label)
            reference = label
            cursor = after_label
            if reference_end is not None:
                explicit = REFERENCE_LABEL_RE.fullmatch(text, after_label, reference_end + 1)
                if explicit is None and reference_end != after_label + 1:
                    cursor = opening + 1
                    continue
                if explicit is not None:
                    reference = source[after_label + 1:reference_end]
                cursor = reference_end + 1
            key = reference_key(reference)
            if key in references:
                yield label, references[key]
            else:
                cursor = opening + 1


def markdown_links_and_anchors(source: str, label: str) -> tuple[list[tuple[str, str]], set[str]]:
    code_ranges: list[tuple[int, int]] = []
    math_ranges = [(segment.start, segment.end) for segment in markdown_math(source, label, code_ranges=code_ranges)]
    masked = list(source)
    for start, end in (*code_ranges, *math_ranges):
        masked[start:end] = re.sub(r"[^\r\n]", " ", source[start:end])
    link_text = "".join(masked)
    link_text = HTML_COMMENT_RE.sub(lambda match: re.sub(r"[^\r\n]", " ", match[0]), link_text)

    html = HTMLLinks(label)
    # HTMLParser accepts malformed tag names such as the `<c,` in `b<c,`
    # and consumes text through the next `>`, which can hide a catalogue anchor.
    html.feed(re.sub(r"<(?=[A-Za-z][A-Za-z0-9-]*[^\w\s/>-])", "&lt;", link_text))
    html.close()
    html.handle_endtag("a")

    references: dict[str, str] = {}
    masked = list(link_text)
    for match in REFERENCE_DEFINITION_RE.finditer(link_text):
        destination = link_destination(link_text, match.end(), len(link_text))
        if destination is None:
            continue
        url, url_end = destination
        tail = REFERENCE_END_RE.match(link_text, url_end)
        if tail is not None and url_end > match.end():
            key = reference_key(source[match.start("id"):match.end("id")])
            references.setdefault(key, url)
            masked[match.start():tail.end()] = re.sub(r"[^\r\n]", " ", link_text[match.start():tail.end()])
    links = [
        (text, unescape(MARKDOWN_ESCAPE_RE.sub(r"\1", destination)))
        for text, destination in inline_markdown_links("".join(masked), source, references)
    ]
    links.extend(html.links)

    heading_anchors: set[str] = set()
    for match in MARKDOWN_HEADING_RE.finditer(link_text):
        heading = source[match.start(1):match.end(1)].strip().rstrip("#").rstrip()
        slug = re.sub(r"[^\w -]", "", heading.lower()).replace(" ", "-")
        anchor = slug
        suffix = 0
        while anchor in heading_anchors:
            suffix += 1
            anchor = f"{slug}-{suffix}"
        heading_anchors.add(anchor)
    return links, html.anchors | heading_anchors


def validate_links(markdown: dict[Path, str], catalogue: dict[str, dict[str, object]]) -> None:
    parsed = {
        path: markdown_links_and_anchors(source, path.relative_to(ROOT).as_posix())
        for path, source in markdown.items()
    }
    for path, (links, _) in parsed.items():
        for label, destination in links:
            url = urlsplit(destination)
            if url.scheme or url.netloc:
                continue
            target = (path.parent / unquote(url.path)).resolve() if url.path else path
            fragment = unquote(url.fragment)
            if target.is_dir() and (target / "README.md").is_file():
                target /= "README.md"

            if path == OVERVIEW and fragment.startswith("theorem-"):
                name = label.strip("`")
                if (name not in catalogue or fragment != anchor_for(name)
                        or target != area_page(topic_for(catalogue[name]))):
                    raise ValueError(f"docs/OVERVIEW.md has a stale catalogue link for {name}")

            valid = target.is_relative_to(ROOT) and (target in parsed or target.exists())
            if valid and fragment:
                if target in parsed:
                    valid = fragment in parsed[target][1]
                else:
                    line = SOURCE_LINE_RE.fullmatch(fragment)
                    valid = bool(line and target.is_file()
                                 and int(line[1]) <= int(line[2] or line[1])
                                 <= len(source_text(target)[0].splitlines()))
            if not valid:
                raise ValueError(f"{path.relative_to(ROOT)}: unresolved link {destination}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the catalogue, documentation links and math delimiters")
    args = parser.parse_args()
    try:
        catalogue, rows, definitions_used = load_catalogue()
        translations = read_translations(catalogue)
        references, bibliography = read_references(catalogue)
        generated = render(catalogue, rows, translations, definitions_used, references, bibliography)
        paths = set(markdown_pages())
        unexpected = sorted(path for path in paths - generated.keys() if path.is_relative_to(AREA_INDEX.parent))
        if unexpected:
            raise ValueError(f"unexpected catalogue page: {unexpected[0].relative_to(ROOT)}")
        if args.check:
            for path, content in generated.items():
                if not path.is_file() or path.read_text(encoding="utf-8") != content:
                    print(f"FAIL {path.relative_to(ROOT)} is stale; run python3 scripts/release/gen_docs.py", file=sys.stderr)
                    return 1
        markdown = {path: path.read_text(encoding="utf-8") for path in sorted(paths - generated.keys())}
        markdown.update(generated)
        validate_overview(catalogue, markdown[OVERVIEW])
        validate_links(markdown, catalogue)
        if args.check:
            area_count = sum(path.parent == AREA_INDEX.parent and path != AREA_INDEX for path in generated)
            print(f"PASS documentation catalogue: {len(catalogue)} declarations across {area_count} areas")
            print(f"PASS source references: {len(references)} theorems, {len(bibliography)} bibliography entries")
        else:
            AREA_INDEX.parent.mkdir(parents=True, exist_ok=True)
            for path, content in generated.items():
                path.write_text(content, encoding="utf-8")
            print(f"Wrote {len(generated)} documentation pages with {len(catalogue)} catalogued declarations")
    except (OSError, UnicodeError, json.JSONDecodeError, ValueError) as exc:
        print(f"gen_docs.py: {exc}", file=sys.stderr)
        return 2
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
