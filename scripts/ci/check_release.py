#!/usr/bin/env python3
"""Run source and metadata checks for a PParabolic release checkout.

The development-name gate is a best-effort check of Lean identifier components.
Each release requires an independent review of the identifier components absent
from the same file at the previous public release.

The baseline is from public commit 587c465. Inheritance is file-scoped, including
the documented NormalizedMomentAndLevelRecurrenceSetup split. The baseline contains
all original components, so changing the matcher requires no baseline refresh.
CI reads the checked-in archive (canonical JSON compressed with zlib and encoded as
lowercase Base32). This check needs no Git history.

Run python3 scripts/release/gen_inherited_identifiers.py with a local repository
containing the pinned public commit (use --repo if needed, and --check to verify).
Keep the revision pinned when editing Lean.
"""

from __future__ import annotations

import argparse
import base64
import binascii
from collections.abc import Iterator
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zlib


ROOT = Path(__file__).resolve().parents[2]
# Source checks must leave a staged tree unchanged.
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "scripts/release"))
try:
    from private_locators import private_locator_offset
finally:
    sys.path.pop(0)

MAX_LEAN_LINES = 10_000
MAX_CHALLENGE_LINES = 1_000
MAX_CHALLENGE_BYTES = 100 * 1024
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
IMPORT_LOCK = ROOT / "Audit" / "Release" / "challenge_imports.lock"
THEOREM_INDEX = ROOT / "Audit" / "Release" / "theorems.json"
TEXT_SUFFIXES = {
    ".cfg", ".json", ".lock", ".md", ".py", ".sh", ".toml", ".txt",
    ".yaml", ".yml", ".lean",
}
TEXT_BASENAMES = {"LICENSE", "NOTICE", "Makefile", "Dockerfile"}
LEAN_SOURCE_LINK = re.compile(
    r"\[[^\]\n]*\]\((?P<path>(?:\.\./)*(?P<lean_path>PParabolic/(?:[\w.'-]+/)*[\w.'-]+\.lean))"
    r"(?P<fragment>#L(?P<line>[0-9]+))\)"
)

# Lean's identifier character classes from Init.Meta.Defs, including escaped
# name components and the suffix characters used in ordinary Lean names.
LEAN_ID_FIRST = (
    r"A-Za-z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2"
    r"\u03a4-\u03a9\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f"
    r"\U0001d49c-\U0001d59f\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
LEAN_ID_REST = LEAN_ID_FIRST + r"0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
LEAN_ID_CHARACTER = re.compile(rf"[{LEAN_ID_REST}]")
LEAN_NAME_COMPONENT = re.compile(
    rf"«(?P<escaped>[^»]*)»|(?<![{LEAN_ID_REST}])(?P<plain>[{LEAN_ID_FIRST}][{LEAN_ID_REST}]*)"
)

# Task codes recur as standalone, snake_case and CamelCase name segments.
# Single-letter codes need more context because they also denote indexed
# quantities and regularity classes. C1, C2 and W11 remain mathematical
# spellings outside the specific task compounds.
NUMBERED_TASK_ROOTS = (
    "bg", "bga", "bgs", "br", "cmp", "cpc", "dc", "dd", "dp",
    "dpdd", "dr", "eus", "hcf", "kdr", "los", "lpm", "mmu", "ncp", "niu",
    "pen", "pnp", "rc", "rcp", "rfc", "rfub", "rgu", "rn", "rot", "rx", "rxf",
    "sc", "wsb",
)
TASK_BOUNDARY = rf"(?<![{LEAN_ID_REST.replace('_', '')}])"
CAMEL_BOUNDARY = rf"(?:{TASK_BOUNDARY}|(?<=[a-z0-9]))"
CAMEL_TASK_ROOTS = "|".join(
    spelling for root in NUMBERED_TASK_ROOTS for spelling in (root.upper(), root.capitalize())
)
DEVELOPMENT_IDENTIFIER = re.compile(
    rf"{TASK_BOUNDARY}(?i:{'|'.join(NUMBERED_TASK_ROOTS)})[0-9]+"
    rf"|{CAMEL_BOUNDARY}(?:{CAMEL_TASK_ROOTS}|HC)[0-9]+"
    rf"|{TASK_BOUNDARY}hc[0-9]+(?=[_A-Z])"
    rf"|{CAMEL_BOUNDARY}(?:DCB|DRPOS|HCStep[0-9]+|Te[0-9]+)(?=$|[^a-z])"
    rf"|{TASK_BOUNDARY}(?i:dcb|drpos)(?=$|[^a-z])"
    rf"|{TASK_BOUNDARY}(?i:p[0-9]+e)(?=$|[^a-z])"
    rf"|{TASK_BOUNDARY}(?i:box)[0-9]+[a-z]{{0,2}}(?=[_A-Z])"
    rf"|{TASK_BOUNDARY}[cC](?:[3-9]|[1-9][0-9]+)(?:_[0-9]+)*[a-z]*(?=[_A-Z])"
    rf"|{TASK_BOUNDARY}[abdeABDEF][1-9][0-9]*(?:_[0-9]+)*[a-z]{{0,2}}(?=[_A-Z])"
    rf"|{TASK_BOUNDARY}c1_(?:full_majorant|stationary)|(?:^|_)tc_c1(?=_|[A-Z]|$)"
    rf"|{TASK_BOUNDARY}(?:[sS]ource_?A|[cC]appedPenaltyA|homtrunc_A)[0-9]+"
    rf"|{TASK_BOUNDARY}[sS]ource_?C(?:[3-9]|[1-9][0-9]+)"
    rf"|{TASK_BOUNDARY}(?:[cC]Data[A-Za-z]*_?C|[rR]othe[A-Za-z]*_?[CT]|"
    rf"[eE]uler[A-Za-z]*_?[CT]|[eE]volutionEulerC)[0-9]+"
    rf"|{TASK_BOUNDARY}eulerAssemblyGroup[0-9]+"
    rf"|{CAMEL_BOUNDARY}C[1-9][0-9]+[a-z]*(?=[_A-Z])"
    r"|(?<=[a-z0-9]{2})C[1-9][0-9]+[a-z]*(?=$|[!?'])"
    rf"|{CAMEL_BOUNDARY}G?C1(?:One|Lambda)"
    rf"|{CAMEL_BOUNDARY}D[0-9]+(?:[ab](?=[A-Z_]|$)|Inner|GoodSlices|Smoothing)"
    rf"|{CAMEL_BOUNDARY}(?:E2a(?=[A-Z_]|$)|F[789][a-z]?(?=[A-Z_!?']|$)|C[3-9]Step[0-9]+)"
    rf"|{TASK_BOUNDARY}FullE[0-9]+Provider"
    r"|(?<=[a-z0-9])E(?:[589]|1[03])(?=$|[!?'])"
    rf"|{TASK_BOUNDARY}d1selected(?=[A-Z_])"
    r"|(?<=[A-Za-z0-9]_)[A-BD-F][1-9][0-9]*[a-z]{0,2}(?=$|[!?'_A-Z])"
    r"|(?<=[A-Za-z0-9]_)[cCdDeEfFtT][1-9][0-9]+[a-z]*(?=$|[!?'_A-Z])"
    r"|(?<=[A-Za-z0-9]_)(?:c[3-9]|box[0-9]+[a-z]{0,2})(?=$|[!?'_])"
    r"|(?<=[A-Za-z0-9]_)f[789][a-z](?=[_A-Z]|$)"
    r"|RegSolSplicePacket"
)
# The binder shorthand is case-sensitive. Keep C1 and C2 for regularity
# and constants, and zero-indexed A and C for mathematical parameters.
DEVELOPMENT_BINDER = re.compile(
    rf"(?:{TASK_BOUNDARY}h|{CAMEL_BOUNDARY}H)(?:A[1-9][0-9]*|C(?:[3-9]|[1-9][0-9]+))"
    rf"|{TASK_BOUNDARY}(?i:final_?s)[0-9]+"
    rf"|{CAMEL_BOUNDARY}Final_?[Ss][0-9]+"
    rf"|{TASK_BOUNDARY}h(?:{'|'.join(NUMBERED_TASK_ROOTS)})[1-9][0-9]*"
    rf"|{TASK_BOUNDARY}(?:h?Cdr[1-9][0-9]*|hD6[0-9]+)"
    rf"|{TASK_BOUNDARY}hE(?:[589]|1[03])(?:red|limit)(?=$|[^a-z])"
    rf"|{TASK_BOUNDARY}(?:h?Ue8(?:cont)?|E8seq)(?=$|[^a-z])"
)

INHERITED_REVISION = "587c465d060940ad735318ac2ea8364c05bc0755"
INHERITED_IDENTIFIERS = Path("scripts/release/inherited_identifiers.b32")

PRIVATE_WORK_WORDS = "work|workspace|research|campaign"
INTERNAL_DOCUMENT_WORDS = "study|session|approval|scope|packet|handoff|notes"
PRIVATE_AUDIT_WORDS = "opus|sol"

FORBIDDEN_REFERENCES = {
    "absolute-home-path": re.compile(
        r"(?<![\w/])/(?:home|Users|root)/[^\s`'\"<>]+"
        r"|\b[A-Z]:[\\/](?:Users|Documents and Settings)[\\/][^\r\n]+"
        r"|(?<![\w~])~(?:[a-z][\w.-]*)?/(?:git|src|projects)/",
        re.IGNORECASE,
    ),
    "tier-path": re.compile(
        r"\b(?:tier[\w.-]*|frozen)[\\/]"
        r"|\bPParabolic\.Frozen(?:\.[A-Za-z_][\w']*)*\b", re.IGNORECASE
    ),
    "private-work-path": re.compile(
        rf"(?<![\w.-])[\w.-]*_(?:{PRIVATE_WORK_WORDS})\b"
        rf"|(?<![\w.-])(?:[\w.-]*[_-])?(?:{PRIVATE_WORK_WORDS})(?:[\\/]|$)"
        rf"|(?<![\w.-])(?:release[-_]infra|(?:{PRIVATE_AUDIT_WORDS})[-_]audit)(?:[\\/]|\b)",
        re.IGNORECASE,
    ),
    "internal-document-file": re.compile(
        rf"\b(?:[\w.-]*[_-])?(?:{INTERNAL_DOCUMENT_WORDS}|review)"
        r"(?:[_-][\w.-]*)?\.(?:md|txt|jsonl?|toml|tsv|ya?ml|pdf|lean)\b",
        re.IGNORECASE,
    ),
    "campaign-label": re.compile(
        r"\b(?!(?:SHA-\d{3}|UTF-8)\b)(?:[A-Z]{2,5}-\d{1,4}|"
        r"(?P<ambiguous_numbered_label>(?!W\d{2}p?\b)[A-Z]\d{2,3}[a-z]?"
        r"(?:[.-][A-Za-z0-9][\w.-]*)?|(?!W\d{2}p?\b)[A-Z]\d{1,2}[a-z]?[.][A-Za-z0-9][\w.-]*)|"
        r"(?:V-)?R\d{1,2}[a-z]?-[A-Z]\w*|V-R\d{1,2}[a-z]?|"
        r"(?:campaign|phase|batch|round)\s+[A-Z0-9-]+|"
        rf"(?:plan|release)-[A-Z][\w-]*|(?:{PRIVATE_AUDIT_WORDS})-audit(?:[-_]\d+)?|"
        r"(?:[Pp]\d{1,3}[a-z]?[.-][A-Za-z0-9][\w.-]*|plan-[a-z][\w-]*))\b"
        r"|\b(?:step|phase|round|batch)[_-]?\d+[a-z]?[\\/]",
    ),
    "private-key": re.compile(r"-----BEGIN (?:[A-Z0-9]+ )*PRIVATE KEY-----"),
    "service-token": re.compile(
        r"\b(?:gh[pousr]_[a-z0-9]{20,}|github_pat_[a-z0-9_]{20,}|"
        r"glpat-[a-z0-9_-]{16,}|xox[baprs]-[a-z0-9-]{10,}|"
        r"(?:AKIA|ASIA)[A-Z0-9]{16}|AIza[a-z0-9_-]{35}|"
        r"sk-(?:(?:proj|svcacct)-)?[a-z0-9_-]{20,})\b",
        re.IGNORECASE,
    ),
    "url-credentials": re.compile(r"\b(?:https?|s?ftp)://[^\s/@:]+:[^\s/@]+@", re.IGNORECASE),
    "literal-credential": re.compile(
        r"\b(?:password|passwd|client[_-]?secret|api[_-]?key|"
        r"(?:access|auth|github|bearer|refresh)[_-]?token)[\"']?"
        r"[ \t]*[:=][ \t]*[\"']?(?![\"'$`<{])[^\s\"'`<>}{]{8,}"
        r"|\bAuthorization\s*:\s*Bearer\s+[a-z0-9._~+/-]{12,}",
        re.IGNORECASE,
    ),
}

# Split identifier words before folding case, including an acronym followed by
# a title-case word (for example PDEHandoff). Digits stay with their words.
IDENTIFIER_CASE_BOUNDARY = re.compile(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])")
IDENTIFIER_SEPARATOR = re.compile(r"[\W_]+")
PROCESS_IDENTIFIER = re.compile(
    rf"\b(?:h?(?:{PRIVATE_WORK_WORDS}|{INTERNAL_DOCUMENT_WORDS}|"
    r"payload|provider|prototype|legacy|stub|task|batch(?:es)?|closeout|worker|"
    r"scaffold|scratch|placeholder|shim|codex|claude|agent|subagent|"
    r"dispatch(?:ed|es|ing|er)?|orchestrat[a-z]*|worktree|wip|todo|fixme|tbd|xxx|hack)s?"
    rf"|production sequence|release infra|(?:{PRIVATE_AUDIT_WORDS}) audit"
    r"|work in progress|to do|fix me)(?=\b|[0-9])"
)
REVIEW_MARKER = r"(?:(?:re ?)?review(?:er)?s?|audit(?: ?(?:fix|round))?)"
TASK_ROUND = rf"(?:r|round|rev|fix|base|rebase|prove|{REVIEW_MARKER})"
PACKET_NUMBER = r"[a-f] ?[1-9][0-9]*(?: ?[a-z]{1,3}[0-9]?)?"
RELEASE_TASK_IDENTIFIER = re.compile(
    rf"\b(?:(?:rel(?:ease)?|port) ?[0-9]+"
    rf"|(?:rel|port|pal ?(?:wie|res)) ?(?:fix|{REVIEW_MARKER})(?: ?[0-9]+|\b)"
    rf"|pal ?(?:wie|res|scope) ?[0-9]+"
    rf"|{REVIEW_MARKER} ?(?:[0-9]+|{PACKET_NUMBER}\b)"
    rf"|{PACKET_NUMBER}(?: ?{TASK_ROUND} ?[0-9]+| ?{REVIEW_MARKER}\b| [0-9]+\b)"
    r"|cl ?w ?[0-9]+"
    r"|ts ?[0-9]+ ?v ?[0-9]+"
    r"|phase ?[0-9]+"
    rf"|(?:{'|'.join(NUMBERED_TASK_ROOTS)}) [0-9]+)"
)


def strip_comments_and_strings(source: str) -> str:
    """Mask Lean comments and literals while preserving positions and newlines."""
    out: list[str] = []
    i = 0
    depth = 0
    in_string = False
    interpolated_string = False
    escaped = False
    line_comment = False
    while i < len(source):
        ch = source[i]
        nxt = source[i + 1] if i + 1 < len(source) else ""
        if line_comment:
            if ch == "\n":
                line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth:
            if ch == "/" and nxt == "-":
                depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if not in_string and ch == "«":
            end = lean_identifier_escape_end(source, i)
            out.append(source[i:end])
            i = end
            continue
        if not in_string and ch == "'":
            end = lean_char_literal_end(source, i)
            if end is not None:
                out.extend("\n" if char == "\n" else " " for char in source[i:end])
                i = end
                continue
        if in_string:
            if interpolated_string and not escaped and ch == "{":
                if nxt == "{":
                    out.extend((" ", " "))
                    i += 2
                    continue
                end = lean_interpolation_end(source, i)
                if end is None:
                    raise ValueError("unterminated Lean string interpolation")
                out.append(" ")
                out.append(strip_comments_and_strings(source[i + 1 : end]))
                out.append(" ")
                i = end + 1
                continue
            if interpolated_string and not escaped and ch == "}" and nxt == "}":
                out.extend((" ", " "))
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            else:
                out.append(" ")
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
                interpolated_string = False
            i += 1
            continue
        if ch == "-" and nxt == "-":
            line_comment = True
            out.extend((" ", " "))
            i += 2
        elif ch == "/" and nxt == "-":
            depth = 1
            out.extend((" ", " "))
            i += 2
        elif ch == "r" and (end := lean_raw_string_end(source, i)) is not None:
            # raw string r"…", r#"…"#, …: no escapes inside (`r"\"` is one backslash)
            out.extend("\n" if char == "\n" else " " for char in source[i:end])
            i = end
        elif ch == '"':
            in_string = True
            interpolated_string = is_lean_interpolated_quote(source, i)
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    if depth:
        raise ValueError("unterminated Lean block comment")
    if in_string:
        raise ValueError("unterminated Lean string literal")
    return "".join(out)


def retain_lean_comments_and_strings(source: str) -> str:
    """Keep Lean comments and literals for release-text checks, masking code."""
    out = ["\n" if ch == "\n" else " " for ch in source]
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
                out[i] = ch
            i += 1
            continue
        if depth:
            out[i] = ch
            if ch == "/" and nxt == "-":
                depth += 1
                out[i + 1] = nxt
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out[i + 1] = nxt
                i += 2
            else:
                i += 1
            continue
        if in_string:
            out[i] = ch
            if not escaped and ch == '"':
                in_string = False
            if ch == "\\" and not escaped:
                escaped = True
            else:
                escaped = False
            i += 1
            continue
        if ch == "«":
            i = lean_identifier_escape_end(source, i)
            continue
        if ch == "-" and nxt == "-":
            line_comment = True
            out[i] = out[i + 1] = "-"
            i += 2
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out[i], out[i + 1] = "/", "-"
            i += 2
            continue
        if ch == '"':
            in_string = True
            out[i] = ch
        i += 1
    return "".join(out)


def is_lean_interpolated_quote(source: str, offset: int) -> bool:
    """Recognize String, Format and MessageData interpolation at an opening quote."""
    return (
        offset >= 2
        and source[offset - 2 : offset] in {"s!", "f!", "m!"}
        and (offset == 2 or not LEAN_ID_CHARACTER.fullmatch(source[offset - 3]))
    )


def lean_interpolation_end(source: str, start: int) -> int | None:
    """Find a string interpolation's closing brace, skipping nested Lean literals/comments."""
    i = start + 1
    brace_depth = 1
    comment_depth = 0
    in_string = False
    interpolated_string = False
    escaped = False
    line_comment = False
    while i < len(source):
        ch = source[i]
        nxt = source[i + 1] if i + 1 < len(source) else ""
        if line_comment:
            if ch == "\n":
                line_comment = False
            i += 1
            continue
        if comment_depth:
            if ch == "/" and nxt == "-":
                comment_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                comment_depth -= 1
                i += 2
            else:
                i += 1
            continue
        if in_string:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            elif interpolated_string and ch == "{":
                if nxt == "{":
                    i += 2
                    continue
                end = lean_interpolation_end(source, i)
                if end is None:
                    return None
                i = end + 1
                continue
            i += 1
            continue
        if ch == "«":
            i = lean_identifier_escape_end(source, i)
            continue
        if ch == "'" and (end := lean_char_literal_end(source, i)) is not None:
            i = end
        elif ch == "r" and (end := lean_raw_string_end(source, i)) is not None:
            i = end
        elif ch == "-" and nxt == "-":
            line_comment = True
            i += 2
        elif ch == "/" and nxt == "-":
            comment_depth = 1
            i += 2
        elif ch == '"':
            in_string = True
            interpolated_string = is_lean_interpolated_quote(source, i)
            i += 1
        elif ch == "{":
            brace_depth += 1
            i += 1
        elif ch == "}":
            brace_depth -= 1
            if brace_depth == 0:
                return i
            i += 1
        else:
            i += 1
    return None


def lean_identifier_escape_end(source: str, start: int) -> int:
    end = source.find("»", start + 1)
    if end == -1:
        raise ValueError("unterminated Lean identifier escape")
    return end + 1


def lean_raw_string_end(source: str, start: int) -> int | None:
    """End (exclusive) of a Lean raw string literal `r#…"…"#…` starting at `start`, or None if `start`
    does not begin one (an `r` that is part of an identifier, or not followed by `#`* and `"`).
    Raises ValueError on an unterminated raw string, so the masker fails closed."""
    if start > 0:
        prev = source[start - 1]
        if prev.isalnum() or prev in "_'.!?⁰ⁱⁿ" or "₀" <= prev <= "ₜ":
            return None
    j = start + 1
    while j < len(source) and source[j] == "#":
        j += 1
    if j >= len(source) or source[j] != '"':
        return None
    hashes = j - start - 1
    close = '"' + "#" * hashes
    end = source.find(close, j + 1)
    if end < 0:
        raise ValueError("unterminated Lean raw string literal")
    return end + len(close)


def lean_char_literal_end(source: str, start: int) -> int | None:
    """Return the end of a supported one-character Lean literal, if present."""
    if start + 2 >= len(source) or source[start] != "'":
        return None
    if start and LEAN_ID_CHARACTER.fullmatch(source[start - 1]):
        return None
    if source[start + 1] != "\\":
        if source[start + 2] == "'" and source[start + 1] not in "\r\n":
            return start + 3
        return None

    payload = start + 2
    if payload >= len(source) or source[payload] in "\r\n":
        return None
    escape = source[payload]
    if escape in "'\\":
        payload += 1
    elif escape == "u" and payload + 1 < len(source) and source[payload + 1] == "{":
        close = source.find("}", payload + 2)
        if close < 0:
            return None
        payload = close + 1
    elif escape in "xu" and payload + 1 < len(source) and source[payload + 1] != "'":
        payload += 1
        while payload < len(source) and source[payload] in "0123456789abcdefABCDEF":
            payload += 1
    elif escape == "o":
        payload += 1
        while payload < len(source) and source[payload] in "01234567":
            payload += 1
    else:
        payload += 1
    if payload < len(source) and source[payload] == "'":
        return payload + 1
    return None


def library_lean_files() -> list[Path]:
    files: list[Path] = []
    for top in ("PParabolic", "Audit", "PParabolicPalomar"):
        directory = ROOT / top
        if directory.exists():
            files.extend(directory.rglob("*.lean"))
    for top in ("PParabolic.lean", "Audit.lean"):
        path = ROOT / top
        if path.exists():
            files.append(path)
    return sorted(set(files))


def tracked_files() -> list[Path]:
    result = subprocess.run(
        ["git", "ls-files", "-z"],
        cwd=ROOT,
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if result.returncode:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        raise RuntimeError(f"cannot read the tracked release inventory ({detail})")
    return sorted(ROOT / os.fsdecode(item) for item in result.stdout.split(b"\0") if item)


def is_text_path(path: Path) -> bool:
    return path.name in TEXT_BASENAMES or path.suffix.lower() in TEXT_SUFFIXES


def validate_comparator_configs(
    errors: list[str], *, release_mode: bool, tracked_paths: set[Path] | None = None
) -> tuple[int, set[Path], dict[str, set[str]]]:
    audit_dir = ROOT / "Audit"
    all_configs = sorted(audit_dir.rglob("comparator.json")) if audit_dir.exists() else []
    configs = sorted(audit_dir.glob("*/comparator.json")) if audit_dir.exists() else []
    nested_configs = set(all_configs) - set(configs)
    for path in sorted(nested_configs):
        errors.append(
            f"{path.relative_to(ROOT)}: comparator configurations must be directly under Audit/<group>/"
        )

    expected_groups: dict[str, list[str]] | None = None
    if IMPORT_LOCK.is_file():
        if release_mode and tracked_paths is not None and IMPORT_LOCK.resolve() not in tracked_paths:
            errors.append(f"reviewed public import lock is not tracked: {IMPORT_LOCK.relative_to(ROOT)}")
        try:
            lock = json.loads(IMPORT_LOCK.read_text(encoding="utf-8"))
            if (
                not isinstance(lock, dict)
                or set(lock) != {"schema_version", "groups"}
                or type(lock["schema_version"]) is not int
                or lock["schema_version"] != 1
                or not isinstance(lock["groups"], dict)
                or not lock["groups"]
            ):
                raise ValueError("expected schema_version 1 and a nonempty groups object")
            expected_groups = lock["groups"]
            for group, modules in expected_groups.items():
                if not isinstance(group, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", group):
                    errors.append(f"{IMPORT_LOCK.relative_to(ROOT)}: invalid group name {group!r}")
                    continue
                if (
                    not isinstance(modules, list)
                    or any(not isinstance(module, str) for module in modules)
                    or modules != sorted(set(modules))
                    or any(
                        module != "PParabolic"
                        and not module.startswith("PParabolic.")
                        for module in modules
                    )
                ):
                    errors.append(
                        f"{IMPORT_LOCK.relative_to(ROOT)}: {group}: expected a sorted unique list of PParabolic imports"
                    )
                    continue
                for module in modules:
                    if not module_path(module).is_file():
                        errors.append(
                            f"{IMPORT_LOCK.relative_to(ROOT)}: {group}: locked module source is missing: {module}"
                        )
        except (OSError, UnicodeError, json.JSONDecodeError, ValueError) as exc:
            errors.append(f"{IMPORT_LOCK.relative_to(ROOT)}: invalid public import lock ({exc})")
    elif release_mode:
        errors.append(f"missing reviewed public import lock: {IMPORT_LOCK.relative_to(ROOT)}")

    if not audit_dir.exists() and release_mode:
        errors.append("release mode requires the Audit/ comparator surface")
    elif audit_dir.exists() and not configs:
        errors.append("Audit/ exists but contains no discoverable Audit/*/comparator.json configurations")

    if expected_groups is not None:
        config_groups = {path.parent.name for path in configs}
        locked_groups = set(expected_groups)
        for group in sorted(locked_groups - config_groups):
            errors.append(f"public import lock lists missing comparator group: {group}")
        for group in sorted(config_groups - locked_groups):
            errors.append(f"comparator group is absent from the reviewed public import lock: {group}")
        if release_mode and tracked_paths is not None:
            for path in configs:
                if path.resolve() not in tracked_paths:
                    errors.append(f"comparator configuration is not tracked: {path.relative_to(ROOT)}")

    if not configs:
        return 0, set(), {}

    configured_challenges: set[Path] = set()
    configured_solutions: set[Path] = set()
    valid_challenges: set[Path] = set()
    comparator_targets: dict[str, set[str]] = {}
    for config_path in configs:
        relative = config_path.relative_to(ROOT)
        config_errors: list[str] = []

        def fail(message: str) -> None:
            config_errors.append(f"{relative}: {message}")

        try:
            config = json.loads(config_path.read_text(encoding="utf-8"))
        except (OSError, UnicodeError, json.JSONDecodeError) as exc:
            fail(f"invalid UTF-8 JSON ({exc})")
            errors.extend(config_errors)
            continue

        keys = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms", "enable_nanoda"}
        if not isinstance(config, dict) or set(config) != keys:
            fail(f"expected exactly the five comparator fields {sorted(keys)}")
            errors.extend(config_errors)
            continue

        group = config_path.parent.name
        expected_challenge = f"Audit.{group}.Challenge"
        expected_solution = f"Audit.{group}.Solution"
        challenge_module = config["challenge_module"]
        solution_module = config["solution_module"]
        if challenge_module != expected_challenge or solution_module != expected_solution:
            fail("challenge/solution module names do not match their file paths")

        theorem_names = config["theorem_names"]
        if (
            not isinstance(theorem_names, list)
            or not theorem_names
            or any(not isinstance(name, str) or not name for name in theorem_names)
            or len(set(theorem_names)) != len(theorem_names)
        ):
            fail("theorem_names must be a nonempty list of unique names")
        axioms = config["permitted_axioms"]
        if (
            not isinstance(axioms, list)
            or any(not isinstance(name, str) for name in axioms)
            or len(axioms) != len(set(axioms))
            or set(axioms) != STANDARD_AXIOMS
        ):
            fail("permitted_axioms must be the three standard axioms")
        if config["enable_nanoda"] is not True:
            fail("enable_nanoda must be true for release comparator runs")

        if not isinstance(challenge_module, str) or not isinstance(solution_module, str):
            fail("challenge_module and solution_module must be strings")
            errors.extend(config_errors)
            continue
        challenge_path = ROOT.joinpath(*expected_challenge.split(".")).with_suffix(".lean")
        solution_path = ROOT.joinpath(*expected_solution.split(".")).with_suffix(".lean")
        if not challenge_path.is_file():
            fail(f"missing {challenge_path.relative_to(ROOT)}")
        else:
            configured_challenges.add(challenge_path.resolve())
            if release_mode and tracked_paths is not None and challenge_path.resolve() not in tracked_paths:
                fail("Challenge source is not tracked")
            challenge_source = challenge_path.read_text(encoding="utf-8")
            challenge_lines = challenge_source.count("\n") + bool(
                challenge_source and not challenge_source.endswith("\n")
            )
            if challenge_lines > MAX_CHALLENGE_LINES:
                fail(f"{challenge_path.relative_to(ROOT)}: exceeds {MAX_CHALLENGE_LINES} lines")
            if len(challenge_source.encode("utf-8")) > MAX_CHALLENGE_BYTES:
                fail(f"{challenge_path.relative_to(ROOT)}: exceeds {MAX_CHALLENGE_BYTES} bytes")
        if not solution_path.is_file():
            fail(f"missing {solution_path.relative_to(ROOT)}")
        else:
            configured_solutions.add(solution_path.resolve())
            if release_mode and tracked_paths is not None and solution_path.resolve() not in tracked_paths:
                fail("Solution source is not tracked")

        if not config_errors and challenge_path.is_file():
            valid_challenges.add(challenge_path.resolve())
            comparator_targets[group] = set(theorem_names)
        errors.extend(config_errors)

        if expected_groups is not None and challenge_path.is_file():
            challenge_module_name = expected_challenge
            try:
                actual_imports = sorted(
                    project_import_closure(challenge_module_name, tracked_sources=tracked_paths)
                )
            except ValueError as exc:
                errors.append(f"{relative}: unsupported import header ({exc})")
                continue
            locked_imports = expected_groups.get(group)
            if isinstance(locked_imports, list) and actual_imports != locked_imports:
                errors.append(
                    f"{relative}: transitive PParabolic imports differ from the reviewed public lock"
                )

    if audit_dir.exists():
        actual_challenges = {p.resolve() for p in audit_dir.rglob("Challenge.lean")}
        actual_solutions = {p.resolve() for p in audit_dir.rglob("Solution.lean")}
        if actual_challenges != configured_challenges:
            errors.append("Audit Challenge.lean files do not match the comparator configurations")
        if actual_solutions != configured_solutions:
            errors.append("Audit Solution.lean files do not match the comparator configurations")
    return len(configs), valid_challenges, comparator_targets


def validate_palomar_configs(
    errors: list[str], tracked_paths: set[Path] | None
) -> tuple[int, set[Path]]:
    surface = ROOT / "PParabolicPalomar"
    expected = {surface / group / "comparator.json" for group in ("Resolutivity", "Wiener")}
    actual = set(surface.rglob("comparator.json"))
    if expected != actual:
        errors.append("Palomar requires the Resolutivity and Wiener comparator configurations")
    challenges = set()
    for path in sorted(expected & actual):
        relative = path.relative_to(ROOT)
        try:
            if path.is_symlink() or path.stat().st_size > 1024 * 1024:
                raise ValueError("config must be a regular file of at most 1 MiB")
            config = json.loads(path.read_text(encoding="utf-8"))
            required = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
            optional = {"definition_names", "enable_nanoda"}
            if not isinstance(config, dict) or not required <= config.keys() <= required | optional:
                raise ValueError("invalid comparator keys")
            group = path.parent.name
            module = f"PParabolicPalomar.{group}"
            for kind in ("Challenge", "Solution"):
                if config[f"{kind.lower()}_module"] != f"{module}.{kind}":
                    raise ValueError(f"{kind} module does not match the file path")
            for key in ("theorem_names", "definition_names", "permitted_axioms"):
                names = config.get(key, [])
                if not isinstance(names, list) or not all(isinstance(n, str) and n for n in names):
                    raise ValueError(f"{key} must contain nonempty names")
                if len(names) != len(set(names)):
                    raise ValueError(f"{key} contains repeated names")
            if not config["theorem_names"] or config.get("definition_names"):
                raise ValueError("the entries require theorem targets and no definition holes")
            if set(config["permitted_axioms"]) != STANDARD_AXIOMS:
                raise ValueError("unexpected permitted axioms")
            if "enable_nanoda" in config and type(config["enable_nanoda"]) is not bool:
                raise ValueError("enable_nanoda must be a boolean")
            challenge, solution, vocabulary = [
                path.with_name(f"{kind}.lean") for kind in ("Challenge", "Solution", "Vocabulary")
            ]
            for source in (path, challenge, solution, vocabulary):
                if not source.is_file() or source.is_symlink():
                    raise ValueError(f"missing regular file {source.relative_to(ROOT)}")
                if tracked_paths is not None and source.resolve() not in tracked_paths:
                    raise ValueError(f"untracked file {source.relative_to(ROOT)}")
            if (source_line_count(challenge) > MAX_CHALLENGE_LINES
                    or challenge.stat().st_size > MAX_CHALLENGE_BYTES):
                raise ValueError("Challenge exceeds the line or byte limit")
            if not set(config["theorem_names"]) <= (
                source_theorem_names(str(challenge)) & source_theorem_names(str(solution))
            ):
                raise ValueError("configured theorem is missing from Challenge or Solution")
            imports = module_imports(config["challenge_module"])
            if not imports or any(not name.startswith("Mathlib.") for name in imports):
                raise ValueError("Challenge must import only Mathlib modules")
            challenges.add(challenge.resolve())
        except (OSError, ValueError) as exc:
            errors.append(f"{relative}: {exc}")
    return len(actual), challenges


@lru_cache(maxsize=None)
def source_theorem_names(source_path: str) -> frozenset[str]:
    """Return theorem and lemma names declared in one Lean source file."""
    code = strip_comments_and_strings(Path(source_path).read_text(encoding="utf-8"))
    scopes: list[tuple[str, str | None]] = []
    declarations: set[str] = set()
    namespace_re = re.compile(r"^\s*namespace\s+([A-Za-z_][\w'.]*)\s*$")
    section_re = re.compile(
        r"^\s*(?:@\[[^\n]*?\]\s*)*(?:(?:noncomputable|public|private|meta)\s+)*"
        r"section(?:\s+[A-Za-z_][\w']*)?\s*$"
    )
    end_re = re.compile(r"^\s*end(?:\s+[A-Za-z_][\w'.]*)?\s*$")
    theorem_re = re.compile(
        r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|local|scoped|public)\s+)*"
        r"(?:theorem|lemma)\s+([A-Za-z_][\w'.]*)\b"
    )

    def current_namespace() -> str:
        return next((value for kind, value in reversed(scopes) if kind == "namespace"), "") or ""

    for line in code.splitlines():
        match = namespace_re.fullmatch(line)
        if match:
            component = match.group(1)
            if component.startswith("_root_."):
                name = component.removeprefix("_root_.")
            else:
                parent = current_namespace()
                name = f"{parent}.{component}" if parent else component
            scopes.append(("namespace", name))
            continue
        if section_re.fullmatch(line):
            scopes.append(("section", None))
            continue
        if end_re.fullmatch(line):
            if scopes:
                scopes.pop()
            continue
        match = theorem_re.match(line)
        if match:
            name = match.group(1)
            if name.startswith("_root_."):
                full_name = name.removeprefix("_root_.")
            else:
                parent = current_namespace()
                full_name = f"{parent}.{name}" if parent else name
            declarations.add(full_name)
    return frozenset(declarations)


def validate_theorem_index(
    errors: list[str], *, release_mode: bool, tracked_paths: set[Path] | None = None,
    comparator_targets: dict[str, set[str]],
) -> None:
    if not THEOREM_INDEX.is_file():
        if release_mode:
            errors.append(f"release mode requires {THEOREM_INDEX.relative_to(ROOT)}")
        return
    if release_mode and tracked_paths is not None and THEOREM_INDEX.resolve() not in tracked_paths:
        errors.append(f"theorem index is not tracked: {THEOREM_INDEX.relative_to(ROOT)}")
    try:
        index = json.loads(THEOREM_INDEX.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        errors.append(f"{THEOREM_INDEX.relative_to(ROOT)}: invalid theorem index ({exc})")
        return
    if (
        not isinstance(index, dict)
        or set(index) != {"schema_version", "statements"}
        or index.get("schema_version") != 1
        or not isinstance(index.get("statements"), list)
    ):
        errors.append(f"{THEOREM_INDEX.relative_to(ROOT)}: expected schema_version 1 and a statements list")
        return

    names: set[str] = set()
    indexed_targets: dict[str, set[str]] = {}
    kind_counts = {"frozen_theorem": 0, "headline_api": 0, "axiom_audit_only": 0}
    for position, entry in enumerate(index["statements"], start=1):
        label = f"{THEOREM_INDEX.relative_to(ROOT)}: statement {position}"
        if not isinstance(entry, dict):
            errors.append(f"{label} must be an object")
            continue
        kind = entry.get("kind")
        expected_fields = (
            {"kind", "lean_name", "module", "comparator_group", "anchor_id"}
            if kind == "frozen_theorem" else
            {"kind", "lean_name", "module", "comparator_group"}
            if kind == "headline_api" else
            {"kind", "lean_name", "module"}
        )
        if kind not in kind_counts or set(entry) != expected_fields:
            errors.append(f"{label} has an invalid kind or field set")
            continue
        name = entry.get("lean_name")
        module = entry.get("module")
        group = entry.get("comparator_group")
        if not isinstance(name, str) or re.fullmatch(r"PParabolic(?:\.[A-Za-z_][\w']*)+", name) is None:
            errors.append(f"{label} has an invalid Lean name")
            continue
        if name in names:
            errors.append(f"{label} duplicates Lean name {name}")
        names.add(name)
        if not isinstance(module, str) or not module.startswith("PParabolic."):
            errors.append(f"{label} has an invalid source module")
        else:
            source_path = module_path(module)
            if not source_path.is_file():
                errors.append(f"{label} source module is missing: {module}")
            else:
                if release_mode and tracked_paths is not None and source_path.resolve() not in tracked_paths:
                    errors.append(f"{label} source module is not tracked: {module}")
                try:
                    if name not in source_theorem_names(str(source_path.resolve())):
                        errors.append(f"{label} is not declared in its stated source module: {module}")
                except (OSError, UnicodeError, ValueError) as exc:
                    errors.append(f"{label} cannot inspect source module {module} ({exc})")
        if kind != "axiom_audit_only":
            if not isinstance(group, str) or group not in comparator_targets:
                errors.append(f"{label} names an unknown comparator group")
            else:
                basename = name.rsplit(".", 1)[-1]
                indexed_targets.setdefault(group, set()).add(
                    f"PParabolic.Comparator.{group}.{basename}"
                )
        if kind == "frozen_theorem" and not isinstance(entry.get("anchor_id"), str):
            errors.append(f"{label} is missing its anchor ID")
        kind_counts[kind] += 1

    if (
        kind_counts["frozen_theorem"] != 114
        or kind_counts["headline_api"] != 6
        or kind_counts["axiom_audit_only"] != 17
    ):
        errors.append(
            f"{THEOREM_INDEX.relative_to(ROOT)}: expected 114 frozen theorems, six comparator API statements, "
            "and seventeen axiom-audit-only statements"
        )
    for group, expected_targets in comparator_targets.items():
        actual_targets = indexed_targets.get(group, set())
        if actual_targets != expected_targets:
            missing = sorted(expected_targets - actual_targets)
            unexpected = sorted(actual_targets - expected_targets)
            errors.append(
                f"{THEOREM_INDEX.relative_to(ROOT)}: {group} target names differ from comparator configuration "
                f"(missing: {missing}; unexpected: {unexpected})"
            )
    for group in sorted(set(indexed_targets) - set(comparator_targets)):
        errors.append(f"{THEOREM_INDEX.relative_to(ROOT)}: indexed group has no validated comparator config: {group}")
    if len(comparator_targets) != 21:
        errors.append(
            f"Audit comparator surface has {len(comparator_targets)} validated groups; expected 21"
        )


def module_path(module: str) -> Path:
    return ROOT.joinpath(*module.split(".")).with_suffix(".lean")


@lru_cache(maxsize=None)
def module_imports(module: str) -> tuple[str, ...]:
    path = module_path(module)
    if not path.is_file():
        return ()
    code = strip_comments_and_strings(path.read_text(encoding="utf-8"))
    imports: list[str] = []
    for line in code.splitlines():
        if not re.match(r"\s*(?:(?:public|meta|[A-Za-z_]\w*)\s+)*import\b", line):
            continue
        match = re.fullmatch(
            r"\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+?)\s*", line
        )
        if match is None:
            raise ValueError(f"unsupported Lean import syntax in {path}: {line.strip()}")
        names = match.group(1).split()
        if not names or "import" in names or any(
            re.fullmatch(r"[^\W\d]\w*'*(?:\.[^\W\d]\w*'*)*", name)
            is None
            for name in names
        ):
            raise ValueError(f"unsupported Lean import syntax in {path}: {line.strip()}")
        imports.extend(names)
    return tuple(imports)


def project_import_closure(
    module: str, *, tracked_sources: set[Path] | None = None
) -> frozenset[str]:
    seen: set[str] = set()
    pending = [module]
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        current_path = module_path(current)
        if not current_path.is_file():
            continue
        if tracked_sources is not None and current_path.resolve() not in tracked_sources:
            continue
        seen.add(current)
        for imported in module_imports(current):
            imported_path = module_path(imported)
            if (
                imported_path.is_file()
                and (tracked_sources is None or imported_path.resolve() in tracked_sources)
            ):
                pending.append(imported)
    return frozenset(name for name in seen if name == "PParabolic" or name.startswith("PParabolic."))


def markdown_math_expressions(readme: str) -> list[str]:
    expressions: list[str] = []
    patterns = (
        re.compile(r"\$\$(.*?)\$\$", re.DOTALL),
        re.compile(r"\\\[(.*?)\\\]", re.DOTALL),
        re.compile(r"```math\s*\n(.*?)```", re.DOTALL | re.IGNORECASE),
        re.compile(r"(?<!\$)\$(?!\$)(.+?)(?<!\$)\$(?!\$)", re.DOTALL),
    )
    for pattern in patterns:
        expressions.extend(match.group(1) for match in pattern.finditer(readme))
    return expressions


@lru_cache(maxsize=None)
def source_line_count(path: Path) -> int:
    return len(path.read_text(encoding="utf-8").splitlines()) if path.is_file() else 0


def mask_source_link_fragments(source: str, markdown: Path) -> str:
    def mask(match: re.Match[str]) -> str:
        if any(part in {".", ".."} for part in match["lean_path"].split("/")):
            return match.group()
        path = (markdown.parent / match["path"]).resolve()
        if (
            not path.is_relative_to(ROOT / "PParabolic")
            or not 1 <= int(match["line"]) <= source_line_count(path)
        ):
            return match.group()
        start, end = match.span("fragment")
        start -= match.start()
        end -= match.start()
        return match.group()[:start] + " " * (end - start) + match.group()[end:]

    return LEAN_SOURCE_LINK.sub(mask, source)


@lru_cache(maxsize=16384)
def identifier_words(name: str) -> str:
    return IDENTIFIER_SEPARATOR.sub(" ", IDENTIFIER_CASE_BOUNDARY.sub(" ", name)).lower().strip()


@lru_cache(maxsize=16384)
def identifier_denial(name: str) -> str | None:
    """Return a reference rule label or the development-identifier diagnostic."""
    for label, pattern in FORBIDDEN_REFERENCES.items():
        # A bare numbered prose label can also name a mathematical quantity
        # or regularity class. Code classifies those spellings with the task
        # patterns below.
        if label == "campaign-label":
            if any(not match["ambiguous_numbered_label"] for match in pattern.finditer(name)):
                return label
        elif pattern.search(name):
            return label

    if DEVELOPMENT_IDENTIFIER.search(name) or DEVELOPMENT_BINDER.search(name):
        return "development-identifier"
    words = identifier_words(name)
    if PROCESS_IDENTIFIER.search(words) or RELEASE_TASK_IDENTIFIER.search(words):
        return "development-identifier"
    return None


def is_development_identifier(name: str) -> bool:
    return identifier_denial(name) is not None


def identifier_spans(code: str) -> Iterator[tuple[str, int, int]]:
    for match in LEAN_NAME_COMPONENT.finditer(code):
        name = match["plain"] if match["plain"] is not None else match["escaped"]
        yield name, match.start(), match.end()


def identifier_components(code: str) -> Iterator[tuple[str, int]]:
    """Yield the full Lean name component and its source offset from masked code."""
    for name, start, _ in identifier_spans(code):
        yield name, start


def qualified_development_offsets(components: list[tuple[str, int]]) -> set[int]:
    """Find development markers whose spelling spans multiple dotted components."""
    words = [identifier_words(name) for name, _ in components]
    spans = []
    start = 0
    for word, (_, offset) in zip(words, components):
        end = start + len(word)
        spans.append((start, end, offset))
        start = end + 1
    offsets = set()
    qualified_words = " ".join(words)
    for pattern in (PROCESS_IDENTIFIER, RELEASE_TASK_IDENTIFIER):
        for match in pattern.finditer(qualified_words):
            covered = [
                offset for start, end, offset in spans
                if start < match.end() and match.start() < end
            ]
            if len(covered) > 1:
                offsets.update(covered)
    return offsets


def introduced_identifier_denials(
    code: str, inherited: set[str]
) -> Iterator[tuple[str, int, str]]:
    qualified = []
    last_end = 0
    for name, start, end in identifier_spans(code):
        if qualified and code[last_end:start] != ".":
            yield from component_denials(qualified, inherited)
            qualified = []
        qualified.append((name, start))
        last_end = end
    if qualified:
        yield from component_denials(qualified, inherited)


def component_denials(
    components: list[tuple[str, int]], inherited: set[str]
) -> Iterator[tuple[str, int, str]]:
    fresh = [(name, offset) for name, offset in components if name not in inherited]
    if not fresh:
        return
    qualified_offsets = qualified_development_offsets(components) if len(components) > 1 else set()
    for name, offset in fresh:
        if (denial := identifier_denial(name)) is not None:
            yield name, offset, denial
        elif offset in qualified_offsets:
            yield name, offset, "development-identifier"


def decode_inherited_identifiers(archive: bytes) -> bytes:
    """Unpack the text archive into its UTF-8 JSON payload."""
    try:
        return zlib.decompress(base64.b32decode(b"".join(archive.split()), casefold=True))
    except (binascii.Error, zlib.error) as exc:
        raise ValueError("invalid inherited identifier archive") from exc


def inherited_identifiers() -> dict[str, list[str]]:
    archive = (ROOT / INHERITED_IDENTIFIERS).read_bytes()
    baseline = json.loads(decode_inherited_identifiers(archive))
    if baseline["revision"] != INHERITED_REVISION or not baseline["files"]:
        raise ValueError("invalid inherited identifier baseline revision or inventory")
    return baseline["files"]


def scan_release_text(paths: list[Path], errors: list[str]) -> None:
    inherited = inherited_identifiers()
    for path in paths:
        try:
            relative_text = path.relative_to(ROOT).as_posix()
        except ValueError:
            continue
        for label, pattern in FORBIDDEN_REFERENCES.items():
            if pattern.search(relative_text):
                errors.append(f"{relative_text}: forbidden release path ({label})")
        absolute = ROOT / path
        try:
            raw = absolute.read_bytes()
            if b"\0" in raw:
                continue
            source = raw.decode("utf-8")
        except OSError as exc:
            errors.append(f"{relative_text}: cannot read release text ({exc})")
            continue
        except UnicodeError as exc:
            if is_text_path(absolute):
                errors.append(f"{relative_text}: invalid UTF-8 release text ({exc})")
            continue
        if (offset := private_locator_offset(relative_text, source)) is not None:
            line = source.count("\n", 0, offset) + 1
            errors.append(f"{relative_text}:{line}: forbidden reference (private-locator)")
        is_lean = absolute.suffix.lower() == ".lean"
        checked_source = retain_lean_comments_and_strings(source) if is_lean else source
        rules = FORBIDDEN_REFERENCES
        views = []
        if absolute.suffix.lower() == ".md":
            rules = {label: pattern for label, pattern in rules.items() if label != "campaign-label"}
            views.append((mask_source_link_fragments(source, absolute),
                          {"campaign-label": FORBIDDEN_REFERENCES["campaign-label"]}))
        views.append((checked_source, rules))
        if is_lean:
            # Imports are code, so the prose-preserving view above intentionally
            # masks them. Check the frozen-module rule against Lean code too.
            code = strip_comments_and_strings(source)
            views.append((code, {"tier-path": FORBIDDEN_REFERENCES["tier-path"]}))
            allowed = set(inherited.get(relative_text, ()))
            for name, offset, denial in introduced_identifier_denials(code, allowed):
                line = source.count("\n", 0, offset) + 1
                if denial == "development-identifier":
                    errors.append(f"{relative_text}:{line}: introduced development identifier {name}")
                else:
                    # Reference rules can match secrets inside escaped names.
                    errors.append(f"{relative_text}:{line}: forbidden reference ({denial}) in introduced identifier")
        reported: set[str] = set()
        for view, rules in views:
            for label, pattern in rules.items():
                if label not in reported and pattern.search(view):
                    errors.append(f"{relative_text}: forbidden reference ({label})")
                    reported.add(label)


def validate_generated_docs(errors: list[str], root: Path) -> None:
    generator = root / "scripts" / "release" / "gen_docs.py"
    if not generator.is_file():
        errors.append("release documentation generator is missing: scripts/release/gen_docs.py")
        return
    result = subprocess.run(
        [sys.executable, "-B", str(generator), "--check"],
        cwd=root,
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
    )
    if result.returncode:
        detail = (result.stderr or result.stdout).strip()
        errors.append(f"generated documentation check failed: {detail}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    inventory_mode = parser.add_mutually_exclusive_group()
    inventory_mode.add_argument(
        "--library-only",
        action="store_true",
        help="check the development library inventory instead of all tracked release files",
    )
    inventory_mode.add_argument(
        "--release-tree", action="store_true",
        help="check a staged release tree using its files as the release inventory",
    )
    parser.add_argument(
        "--allow-registered-drafts", type=Path, metavar="MANIFEST",
        help="allow proof holes validated by the development guard (requires --library-only)",
    )
    parser.add_argument(
        "--generated-docs-root", type=Path, metavar="TREE",
        help="check regenerated catalogue pages in a staging tree during a development landing",
    )
    args = parser.parse_args()

    draft_holes = {}
    if args.allow_registered_drafts is not None:
        if not args.library_only:
            parser.error("--allow-registered-drafts requires --library-only")
        from registered_drafts import validated_draft_holes

        draft_holes = validated_draft_holes(ROOT, args.allow_registered_drafts)
    if args.generated_docs_root is not None and args.allow_registered_drafts is None:
        parser.error("--generated-docs-root requires --allow-registered-drafts")

    errors: list[str] = []
    if args.library_only:
        inventory = library_lean_files()
    elif args.release_tree:
        inventory = sorted(path for path in ROOT.rglob("*") if path.is_file())
    else:
        inventory = tracked_files()
    tracked_paths = {path.resolve() for path in inventory} if not args.library_only else None
    files = sorted(path for path in inventory if path.suffix == ".lean")
    if not files:
        errors.append("no production or audit Lean modules were found")

    comparator_count, configured_challenges, comparator_targets = validate_comparator_configs(
        errors, release_mode=not args.library_only, tracked_paths=tracked_paths
    )
    palomar_count, palomar_challenges = validate_palomar_configs(errors, tracked_paths)
    configured_challenges.update(palomar_challenges)
    validate_theorem_index(
        errors, release_mode=not args.library_only, tracked_paths=tracked_paths,
        comparator_targets=comparator_targets,
    )
    validate_generated_docs(errors, (args.generated_docs_root or ROOT).resolve())
    for path in files:
        relative = path.relative_to(ROOT)
        if not path.is_file():
            errors.append(f"tracked Lean source is missing: {relative}")
            continue
        if path.is_symlink():
            errors.append(f"Lean source is a symlink: {relative}")
            continue
        resolved = path.resolve()
        allowed_holes = draft_holes.get(resolved, ())
        try:
            # The guard records offsets in the original UTF-8 text, including line endings.
            if allowed_holes:
                source = path.read_bytes().decode("utf-8")
            else:
                source = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError) as exc:
            errors.append(f"{relative}: cannot read UTF-8 source ({exc})")
            continue
        lines = source.count("\n") + bool(source and not source.endswith("\n"))
        if lines > MAX_LEAN_LINES:
            errors.append(f"{relative}: exceeds {MAX_LEAN_LINES} lines")
        code = strip_comments_and_strings(source)
        if not re.match(r"\A[ \t\r\n]*module[ \t]*(?:\r?\n|\Z)", code):
            errors.append(f"{relative}: module must be the first command after comments")
        if resolved not in configured_challenges and any(
            hole.span() not in allowed_holes or hole.group() != "sorry"
            for hole in re.finditer(r"\b(?:sorry|admit)\b", code)
        ):
            errors.append(f"{relative}: proof hole outside a configured comparator challenge")

    if args.library_only:
        text_paths: set[Path] = {ROOT / "README.md", ROOT / "scripts" / "ci" / "run_comparator.sh"}
        for directory in (ROOT / ".github", ROOT / "Audit", ROOT / "PParabolicPalomar"):
            if directory.exists():
                text_paths.update(path for path in directory.rglob("*") if path.is_file())
        text_paths.update(path for path in (ROOT / "docs").rglob("*")
                          if path.suffix.lower() == ".md" and path.is_file())
        text_paths.update(files)
        label = "development library"
    else:
        text_paths = set(inventory)
        label = "release"
    scan_release_text(sorted(text_paths), errors)

    readme_path = ROOT / "README.md"
    if readme_path.is_file():
        readme = readme_path.read_text(encoding="utf-8")
        if r"\operatorname" in readme:
            errors.append("README.md: GitHub math does not support \\operatorname")
        for math in markdown_math_expressions(readme):
            if re.search(r"[<>](?=[A-Za-z\\])", math):
                errors.append("README.md: use a math command instead of < or > before a letter or command")
                break
        if "leanprover/lean4:v4.37.1" not in readme:
            errors.append("README.md: pinned Lean toolchain is missing or stale")
        if "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf" not in readme:
            errors.append("README.md: pinned Mathlib revision is missing or stale")

    if errors:
        for error in errors:
            print(f"FAIL {error}", file=sys.stderr)
        return 1
    print(f"PASS {label} source checks: {len(files)} Lean files, {comparator_count} Audit and {palomar_count} Palomar comparator configurations")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RuntimeError, ValueError) as exc:
        print(f"check_release.py: {exc}", file=sys.stderr)
        raise SystemExit(2)
