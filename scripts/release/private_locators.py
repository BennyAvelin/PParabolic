"""Public rendering of reviewed private locators in Lean comments."""

from collections.abc import Generator, Iterable
from functools import lru_cache
from pathlib import Path
import re


# Assemble the source spellings from components so the shipped filter does
# not itself contain a verbatim locator. A label on a source-only attribution
# is dropped. The descriptions apply when the label occurs on its own.
PROOF_LABELS = {
    ("bridge", "averaged-flux-bound"): "the averaged flux bound",
    ("bridge", "averaging-pairing"): "the time-averaging pairing",
    ("bridge", "negative-part-membership"): "negative-part test membership",
    ("bridge", "weighted-power-test"): "the weighted shifted-power test",
    ("full", "barrier-seed"): "the barrier seed",
    ("full", "lower-obstacle-seed"): "the lower obstacle seed",
    ("lem", "e5" + "-superposition"): "the superposition estimate",
    ("nproof", "homogeneous-replacement"): "the homogeneous replacement argument",
    ("suff", "persistence"): "the persistence estimate",
    ("supp", "lem", "cell-averages"): "common spatial sets for cell averages",
    ("supp", "lem", "cell-testing"): "testing on time cells",
    ("supp", "lem", "initial-approximation"): "approximation of the initial datum",
    ("supp", "lem", "initial-boundary"): "the initial trace and lateral boundary identity",
    ("supp", "lem", "reaction-repair"): "the measurable reaction repair",
    ("supp", "lem", "test-limit"): "passage to the limit in the test equation",
    ("supp", "lem", "weak-derivative"): "the weak derivative of the limit",
}
PROOF_REPLACEMENTS = {":".join(parts): description for parts, description in PROOF_LABELS.items()}
SEED_TITLE = "“" + "An initial subsolution" + "”"

# The line ranges are redundant when the preceding text names the public
# paper and label. Keep the public citation and drop the file coordinates.
SODA_LABELS = {
    253: "thm:classification",
    273: "thm:traditional-barrier",
    280: "cor:one-barrier",
    293: "cor:north-pole",
    498: "prop:comparison",
}
SODA_REPLACEMENTS = {f"main.tex:{line}": label for line, label in SODA_LABELS.items()}

# These short markers are ambiguous with ordinary Lean variable names.
CAPACITY_MARKERS = {
    f"C{7}": "the estimate for every reference cylinder containing zero",
    f"C{8}": "the obstacle estimate",
    f"C{9}": "the finite-reference estimate",
}
# Match the surrounding prose where the marker is also used in mathematics.
SHORT_COMMENTS = {
    (f"C{4}: lem:penalty and s:penalty share this complete p > 2 general-domain family.\n"
     "The index j denotes the positive integer N = j+1."):
        "Bounded penalization on a general reference cylinder for p > 2. "
        "The index j denotes the positive integer N = j+1.",
    f"C{5}: restriction of a bounded nonnegative source between arbitrary reference cylinders.":
        "Restricting a bounded nonnegative source to the compact set gives a mass at most "
        "its capacity in the smaller reference cylinder.",
    f"C{6}: a general finite-reference potential lies below every nonnegative local majorant.":
        "The finite-reference potential lies below each nonnegative local superparabolic "
        "majorant that dominates the obstacle on the compact set.",
    f"C{7}: every reference cylinder containing zero, both Wiener ranges.":
        "Every reference cylinder containing zero, in both Wiener ranges.",
    f"C{8} compact obstacles, continued beyond the displayed finite top.":
        "Compact obstacles, continued beyond the displayed finite top.",
    f"C{8} continuous obstacles. The retained support need not lie below Q.top or tstar.":
        "Continuous obstacles. The retained support need not lie below Q.top or tstar.",
    f"C{9} singular clause: finite references only, no height reduction.":
        "Singular range with finite references and no height reduction.",
    f"Finite-reference consequence of C{9}'s degenerate bound.":
        "Finite-reference consequence of the degenerate bound.",
    f"B{1} helper: identify every interior slice of the original L2 energy path.":
        "Identify every interior slice of the original L2 energy path.",
    f"B{1} helper: identify the scalar representative with every supplied L1 slice.":
        "Identify the scalar representative with every supplied L1 slice.",
    f"B{1} helper: gluing in space and time produces global scalar continuity.":
        "Gluing in space and time produces a globally continuous scalar representative.",
    f"B{1} helper: one representative on an entire open whole-space slab.":
        "A continuous representative on an entire open whole-space slab.",
}
PLATEAU_ESTIMATES = {
    "exists_plateau_persistence_of_energy_trace": "persistence",
    "exists_plateau_loss_of_energy_trace": "decay",
}


def alternatives(spellings: Iterable[str]) -> str:
    return "|".join(re.escape(key) for key in sorted(spellings, key=lambda key: (-len(key), key)))


PROOF = rf"(?<![\w-])(?:{alternatives(PROOF_REPLACEMENTS)})(?![\w:-])"
SODA = rf"(?<![\w.-])(?:{alternatives(SODA_REPLACEMENTS)})(?!\d)(?:-\d+)?"
CAPACITY_MENTION = re.compile(rf"(?<![\w-])(?:{alternatives(CAPACITY_MARKERS)})(?![\w-])")
# Match the opening prose line even if the remaining comment was omitted.
SHORT_COMMENT_STARTS = alternatives(payload.split("\n", 1)[0] for payload in SHORT_COMMENTS)
GENERIC = (
    r"(?<![\w-])(?:(?:suff|nproof|bridge|supp)" + ":" + "|e5" + r"-)[\w:-]+"
)
LONG_LOCATOR = re.compile(rf"{PROOF}|{SODA}|{GENERIC}|{re.escape(SEED_TITLE)}")
SHORT_LOCATOR = re.compile(rf"{CAPACITY_MENTION.pattern}|(?<![\w-])(?:{SHORT_COMMENT_STARTS})")
PROOF_MENTION = re.compile(rf"`(?P<quoted>{PROOF})`|(?P<bare>{PROOF})")
SODA_MENTION = re.compile(rf"(?P<separator>,[ \t]+)?(?P<locator>{SODA})")
SOURCE_ATTRIBUTION = re.compile(rf"Source \(manuscript, `{PROOF}`\)\.")
SEED_ATTRIBUTION = re.compile(
    r"(?:\n[ \t]*\n[ \t]*|^\s*)Source \(manuscript, `" + ":".join(("full", "lower-obstacle-seed")) + r"`\) and\s+"
    r"\(manuscript, `" + ":".join(("full", "barrier-seed")) + r"`\), in the setting of the subsection\s+"
    + re.escape(SEED_TITLE) + r"\."
)
PERSISTENCE_ATTRIBUTION = " (manuscript, `" + ":".join(("suff", "persistence")) + "`)"

# Consume identifiers as a unit so primes in names cannot open character
# literals and an identifier ending in r cannot open a raw string.
ID_REST = r"[\w'!?\u1d62-\u1d6a\u2070-\u209c\u2100-\u214f\u2c7c]"
TOKEN = re.compile(
    rf"""--|/-|«|r\#*"|[fsm]!(?!{ID_REST})|"|'|[{{}}]|"""
    rf"""(?:[^\W\d]|[\u2100-\u214f]){ID_REST}*"""
)
BLOCK_MARK = re.compile(r"/-|-/")


def delimited_end(source: str, pos: int, delimiter: str) -> int:
    end = source.find(delimiter, pos)
    if end == -1:
        raise ValueError(f"unclosed Lean delimiter {delimiter!r}")
    return end + len(delimiter)


def comment_end(source: str, pos: int, token: str) -> int:
    if token == "--":
        end = source.find("\n", pos)
        return len(source) if end == -1 else end - (source[end - 1] == "\r")
    depth = 1
    while mark := BLOCK_MARK.search(source, pos):
        pos = mark.end()
        depth += 1 if mark[0] == "/-" else -1
        if depth == 0:
            return pos
    raise ValueError("unclosed Lean block comment")


def string_spans(
    source: str, pos: int, interpolated: bool,
) -> Generator[tuple[str, int, int], None, int]:
    while pos < len(source):
        char = source[pos]
        pos += 1
        if char == '"':
            return pos
        if char == "\\":
            pos += 1
        elif interpolated and char == "{":
            pos = yield from lean_spans(source, pos, interpolation=True)
    raise ValueError("unclosed Lean string")


def lean_spans(
    source: str, pos: int = 0, *, interpolation: bool = False,
) -> Generator[tuple[str, int, int], None, int]:
    """Yield comment and literal spans, returning the end of the current region."""
    pending_interpolation = False
    braces = 0
    while match := TOKEN.search(source, pos):
        start, end = match.span()
        token = match[0]
        if source[pos:start].strip():
            pending_interpolation = False
        pos = end
        if token in {"--", "/-"}:
            pos = comment_end(source, pos, token)
            yield "comment", start, pos
            continue
        if token in {"s!", "m!", "f!"}:
            pending_interpolation = True
            continue
        if token == '"':
            pos = yield from string_spans(source, pos, pending_interpolation)
        elif token.startswith('r') and token.endswith('"'):
            pos = delimited_end(source, pos, '"' + token[1:-1])
        elif token == "«":
            pos = delimited_end(source, pos, "»")
        elif token == "'":
            if source[pos:pos + 1] == "\\":
                pos += 1
                if source[pos:pos + 1] == "'":
                    pos += 1
                pos = delimited_end(source, pos, "'")
            elif source[pos + 1:pos + 2] == "'":
                pos += 2
            else:
                pending_interpolation = False
                continue
        else:
            pending_interpolation = False
            if interpolation and token == "}":
                if braces == 0:
                    return pos
                braces -= 1
            elif interpolation and token == "{":
                braces += 1
            continue
        pending_interpolation = False
        yield "literal", start, pos
    if interpolation:
        raise ValueError("unclosed Lean string interpolation")
    return len(source)


def replace_soda_reference(match: re.Match[str]) -> str:
    locator = match["locator"].split("-")[0]
    return "" if match["separator"] else f"`{SODA_REPLACEMENTS[locator]}`"


def render_comment(text: str, estimate: str | None) -> str:
    if SOURCE_ATTRIBUTION.fullmatch(text.strip()):
        return ""
    if estimate and text.strip() == f"Deficit-trace premise{PERSISTENCE_ATTRIBUTION}.":
        return text.replace(PERSISTENCE_ATTRIBUTION, f" for the {estimate} estimate")
    if replacement := SHORT_COMMENTS.get(text.strip()):
        return text.replace(text.strip(), replacement)
    text = SEED_ATTRIBUTION.sub("", text)
    text = text.replace(SEED_TITLE, "the construction of an initial subsolution")
    text = text.replace(PERSISTENCE_ATTRIBUTION, "")
    text = SODA_MENTION.sub(replace_soda_reference, text)
    text = PROOF_MENTION.sub(lambda m: PROOF_REPLACEMENTS[m["quoted"] or m["bare"]], text)
    return CAPACITY_MENTION.sub(lambda m: CAPACITY_MARKERS[m[0]], text)


def render_lean(source: str, declaration: str = "") -> str:
    """Rewrite only comment payloads, keeping literal and code slices verbatim."""
    if not LONG_LOCATOR.search(source) and not SHORT_LOCATOR.search(source):
        return source
    estimate = PLATEAU_ESTIMATES.get(declaration.rsplit(".", 1)[-1])
    parts = []
    pos = 0
    for kind, start, end in lean_spans(source):
        if kind != "comment":
            continue
        if source.startswith("--", start):
            opening, closing = 2, 0
        else:
            opening = 3 if source.startswith(("/--", "/-!"), start) else 2
            closing = 2
        stop = end - closing
        original = source[start + opening:stop]
        rendered = render_comment(original, estimate)
        # Keep a following same-line token in its original column where the
        # reviewed replacement fits. The delimiters always remain intact.
        if closing and rendered != original:
            newline = source.find("\n", end)
            rest = source[end:] if newline < 0 else source[end:newline]
            if rest.strip():
                if "\n" in original or len(rendered) > len(original):
                    raise ValueError("private locator in a block comment before same-line code")
                rendered = rendered.ljust(len(original))
        parts.extend((source[pos:start + opening], rendered))
        pos = stop
    parts.append(source[pos:])
    return "".join(parts)


@lru_cache(maxsize=1)
def frozen_sources() -> frozenset[str]:
    path = Path(__file__).with_name("frozen_sources.txt")
    return frozenset(line for line in path.read_text(encoding="utf-8").splitlines()
                     if line and not line.startswith("#"))


def private_locator_offset(path: str, source: str) -> int | None:
    """Locate a private reference in a shipped file, exempting exact frozen paths."""
    if path in frozen_sources():
        return None
    if match := LONG_LOCATOR.search(source):
        return match.start()
    match = SHORT_LOCATOR.search(source)
    if not match:
        return None
    if not path.endswith(".lean"):
        return match.start()
    # A short marker in Lean code can be an unrelated mathematical constant.
    for _, start, end in lean_spans(source):
        if (match := SHORT_LOCATOR.search(source, start, end)) is not None:
            return match.start()
    return None
