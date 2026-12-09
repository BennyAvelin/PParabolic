#!/usr/bin/env python3
"""Build docs/manuscript_labels.json from a compiled manuscript.

Usage: manuscript_labels.py PAPER_ID MANUSCRIPT.tex MANUSCRIPT.aux [OUTPUT.json]

The reference strings in docs/references.json cite the current paper version by
LaTeX label, written as ``{label}``. This script records, for every label in the
compiled manuscript, the printed form of the reference, e.g. ``Theorem 5.2``,
``Subsection 3.1`` or ``(5.15)``. Labels of unnumbered displays are omitted. Rerun it on the source of each posted version
so that the rendered documentation follows that version's numbering.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUTPUT = ROOT / "docs" / "manuscript_labels.json"

NEWLABEL = re.compile(r"^\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}\{[^{}]*\}\{.*\}\{([A-Za-z*]+)\.[^{}]*\}\{[^{}]*\}\}\s*$")
ENVIRONMENT_NAMES = {
    "theorem": "Theorem",
    "proposition": "Proposition",
    "lemma": "Lemma",
    "corollary": "Corollary",
    "definition": "Definition",
    "remark": "Remark",
    "example": "Example",
}
ANCHOR_NAMES = {
    "section": "Section",
    "subsection": "Subsection",
    "subsubsection": "Subsubsection",
    "table": "Table",
    "figure": "Figure",
}
BEGIN = re.compile(r"\\(begin|end)\{(" + "|".join(ENVIRONMENT_NAMES) + r")\*?\}")


def strip_comments(text: str) -> str:
    """Blank out LaTeX comments, keeping offsets."""
    return re.sub(r"(?<!\\)%[^\n]*", lambda m: " " * len(m.group()), text)


def enclosing_environments(tex: str) -> dict[str, str]:
    """Map each label to the theorem-like environment enclosing it, if any."""
    events = [(m.start(), m.group(1), m.group(2)) for m in BEGIN.finditer(tex)]
    events += [(m.start(), "label", m.group(1)) for m in re.finditer(r"\\label\{([^{}]+)\}", tex)]
    events.sort()
    stack: list[str] = []
    result: dict[str, str] = {}
    for _, kind, name in events:
        if kind == "begin":
            stack.append(name)
        elif kind == "end":
            if stack and stack[-1] == name:
                stack.pop()
        elif stack:
            result[name] = stack[-1]
    return result


def main(argv: list[str]) -> int:
    if len(argv) not in (4, 5):
        print(__doc__, file=sys.stderr)
        return 2
    paper, tex_path, aux_path = argv[1:4]
    output = Path(argv[4]) if len(argv) == 5 else DEFAULT_OUTPUT
    tex = strip_comments(Path(tex_path).read_text(encoding="utf-8"))
    environments = enclosing_environments(tex)
    aux = Path(aux_path).read_text(encoding="utf-8")
    # mathtools marks the referenced displays; under showonlyrefs only these are numbered.
    showonlyrefs = "\\MT@newlabel" in aux
    numbered_displays = set(re.findall(r"^\\MT@newlabel\{([^{}]+)\}", aux, re.MULTILINE))
    labels: dict[str, str] = {}
    for line in aux.splitlines():
        match = NEWLABEL.match(line)
        if not match:
            continue
        label, number, anchor = match.groups()
        display = anchor == "equation" or label.startswith("eq:")
        if display and (anchor != "equation" or (showonlyrefs and label not in numbered_displays)):
            # With mathtools' showonlyrefs, an unreferenced display prints no number and its
            # label inherits an unrelated counter: such a label cannot be cited by number.
            continue
        if anchor == "equation":
            printed = f"({number})"
        elif anchor == "theorem":
            environment = environments.get(label)
            if environment is None:
                raise SystemExit(f"{label}: theorem counter outside a known environment")
            printed = f"{ENVIRONMENT_NAMES[environment]} {number}"
        elif anchor == "appendix" or (anchor == "section" and number[:1].isalpha()):
            printed = f"Appendix {number}"
        elif anchor in ANCHOR_NAMES:
            printed = f"{ANCHOR_NAMES[anchor]} {number}"
        else:
            continue
        labels[label] = printed
    output.write_text(
        json.dumps({"schema_version": 1, "paper": paper, "labels": dict(sorted(labels.items()))},
                   indent=1, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"{output}: {len(labels)} labels for {paper}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
