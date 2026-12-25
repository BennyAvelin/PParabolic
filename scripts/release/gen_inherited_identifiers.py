#!/usr/bin/env python3
"""Regenerate the file-scoped Lean identifier baseline from public source."""

from __future__ import annotations

import argparse
import base64
from collections.abc import Iterator
import json
import os
from pathlib import Path
import subprocess
import sys
import zlib

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci"))
from check_release import (
    INHERITED_IDENTIFIERS,
    INHERITED_REVISION,
    ROOT,
    decode_inherited_identifiers,
    identifier_components,
    strip_comments_and_strings,
)

SPLIT_SOURCE = "PParabolic/Regularity/Continuity/NormalizedMomentAndLevelRecurrence.lean"
SPLIT_TARGET = SPLIT_SOURCE.removesuffix(".lean") + "Setup.lean"


def lean_blobs(repo: Path, tree: str) -> Iterator[tuple[str, str]]:
    """Read the exact Lean blobs at a local Git tree."""
    git = ["git", "-C", str(repo)]
    env = {**os.environ, "GIT_NO_LAZY_FETCH": "1"}
    entries = subprocess.check_output([*git, "ls-tree", "-rz", tree], env=env)
    with subprocess.Popen(
        [*git, "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, env=env
    ) as blobs:
        assert blobs.stdin is not None and blobs.stdout is not None
        for entry in entries.split(b"\0"):
            if not entry:
                continue
            metadata, path = entry.split(b"\t", 1)
            if not path.endswith(b".lean"):
                continue
            mode, kind, oid = metadata.split()
            if mode not in {b"100644", b"100755"} or kind != b"blob":
                raise ValueError(f"{path!r} is not a regular Lean source blob")
            blobs.stdin.write(oid + b"\n")
            blobs.stdin.flush()
            header = blobs.stdout.readline().split()
            if len(header) != 3 or header[:2] != [oid, b"blob"]:
                raise ValueError(f"Git could not read the public blob for {path!r}")
            size = int(header[2])
            raw = blobs.stdout.read(size)
            if len(raw) != size or blobs.stdout.read(1) != b"\n":
                raise ValueError(f"truncated Git blob for {path!r}")
            yield path.decode("utf-8"), raw.decode("utf-8")
        blobs.stdin.close()
        if blobs.wait():
            raise ValueError("Git blob reader failed")


def components(source: str) -> list[str]:
    return sorted({name for name, _ in identifier_components(strip_comments_and_strings(source))})


def baseline_payload(repo: Path) -> bytes:
    files = {}
    for path, source in lean_blobs(repo, INHERITED_REVISION):
        files[path] = components(source)
        if path == SPLIT_SOURCE:
            # At the pinned revision the setup file's moved text comes from
            # lines 1 through 2112 and the final two namespace-closing lines.
            lines = source.splitlines(keepends=True)
            files[SPLIT_TARGET] = components("".join(lines[:2112] + lines[-2:]))
    if SPLIT_TARGET not in files:
        raise ValueError("public baseline is missing the source of the documented split")
    return json.dumps(
        {"revision": INHERITED_REVISION, "files": files},
        ensure_ascii=False, sort_keys=True, separators=(",", ":"),
    ).encode("utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT, help="local Git repo with the pinned commit")
    parser.add_argument("--check", action="store_true", help="compare the checked-in payload to public source")
    args = parser.parse_args()
    archive = ROOT / INHERITED_IDENTIFIERS
    payload = baseline_payload(args.repo)
    if args.check:
        # Compare canonical payloads so zlib version differences are immaterial.
        if decode_inherited_identifiers(archive.read_bytes()) != payload:
            print(f"{INHERITED_IDENTIFIERS} differs from the pinned public baseline", file=sys.stderr)
            return 1
        print(f"PASS {INHERITED_IDENTIFIERS} matches {INHERITED_REVISION}")
    else:
        encoded = base64.b32encode(zlib.compress(payload, level=9)).decode("ascii").lower()
        lines = (encoded[i : i + 76] for i in range(0, len(encoded), 76))
        archive.write_text("\n".join(lines) + "\n", encoding="ascii")
        print(f"Wrote {INHERITED_IDENTIFIERS} from {INHERITED_REVISION}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"gen_inherited_identifiers.py: {exc}")
