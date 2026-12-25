#!/usr/bin/env python3
"""Create a clean one-group Lake project using trusted compiled artifacts."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def fail(message: str) -> None:
    raise SystemExit(f"prepare_comparator_replay.py: {message}")


def lake_environment(root: Path) -> str:
    lake = os.environ.get("LAKE_BIN")
    if not lake or not Path(lake).is_file():
        fail("LAKE_BIN must identify the selected toolchain's Lake executable")
    code = (
        "import json, os; print(json.dumps({'LEAN_SYSROOT': os.environ.get('LEAN_SYSROOT', '')}))"
    )
    clean_env = os.environ.copy()
    clean_env.pop("LEAN_PATH", None)
    result = subprocess.run(
        [lake, "env", "python3", "-c", code],
        cwd=root,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=clean_env,
        check=False,
    )
    if result.returncode:
        fail(result.stderr.strip() or f"lake env failed with exit code {result.returncode}")
    try:
        data = json.loads(result.stdout.strip().splitlines()[-1])
    except (IndexError, json.JSONDecodeError) as exc:
        fail(f"could not read Lean build paths from lake env ({exc})")
    lean_sysroot = data.get("LEAN_SYSROOT", "")
    if not lean_sysroot:
        fail("lake env did not provide LEAN_SYSROOT")
    return lean_sysroot


def workspace_artifact_dirs(artifact_root: Path, lean_sysroot: str) -> list[Path]:
    """Discover only the project and package artifacts pinned by this Lake workspace."""
    manifest_path = artifact_root / "lake-manifest.json"
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as exc:
        fail(f"cannot read pinned Lake manifest ({exc})")
    if not isinstance(manifest, dict) or not isinstance(manifest.get("packages"), list):
        fail("pinned Lake manifest has no package list")

    candidates = [artifact_root / ".lake" / "build" / "lib" / "lean"]
    for package in manifest["packages"]:
        if not isinstance(package, dict):
            fail("pinned Lake manifest contains a malformed package entry")
        package_name = package.get("name")
        package_dir = package.get("dir")
        if package_dir is None:
            if not isinstance(package_name, str) or Path(package_name).name != package_name:
                fail("pinned Lake manifest has a package without a safe directory")
            package_dir = artifact_root / ".lake" / "packages" / package_name
        else:
            package_dir = Path(package_dir)
            if not package_dir.is_absolute():
                package_dir = artifact_root / package_dir
        candidates.append(Path(package_dir) / ".lake" / "build" / "lib" / "lean")

    system_artifacts = (Path(lean_sysroot).resolve() / "lib" / "lean").resolve()
    result: list[Path] = []
    for candidate in candidates:
        if not candidate.is_dir():
            continue
        resolved = candidate.resolve()
        if resolved != system_artifacts and resolved not in result:
            result.append(resolved)
    root_artifacts = (artifact_root / ".lake" / "build" / "lib" / "lean").resolve()
    if root_artifacts not in result:
        fail(f"pinned workspace build artifacts are missing: {root_artifacts}")
    return result


def make_replay_project(
    source_root: Path,
    artifact_root: Path,
    surface: str,
    group: str,
    replay: Path,
    lean_sysroot: str,
) -> None:
    source = source_root / surface / group
    if not source.is_dir():
        fail(f"missing comparator group source: {surface}/{group}")
    if any(replay.iterdir()):
        fail("replay directory must be empty")

    replay_group = replay / surface / group
    replay_group.mkdir(parents=True)
    for path in sorted(source.rglob("*")):
        relative = path.relative_to(source)
        target = replay_group / relative
        if path.is_symlink():
            fail(f"comparator group contains a symlink: Audit/{group}/{relative}")
        if path.is_dir():
            target.mkdir(parents=True, exist_ok=True)
            continue
        if not path.is_file():
            fail(f"comparator group contains a non-regular entry: Audit/{group}/{relative}")
        if path.suffix in {".olean", ".ilean", ".trace", ".c", ".o", ".ir"}:
            # Never carry build output from the authoring checkout into replay.
            continue
        if path.name != "comparator.json" and path.suffix != ".lean":
            fail(f"unexpected comparator group file: {surface}/{group}/{relative}")
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, target)
    shutil.copy2(artifact_root / "lean-toolchain", replay / "lean-toolchain")
    (replay / "tmp").mkdir()

    root_artifacts = (artifact_root / ".lake" / "build" / "lib" / "lean").resolve()
    artifact_dirs = workspace_artifact_dirs(artifact_root, lean_sysroot)

    manifest_base = {
        "version": "1.2.0",
        "packagesDir": ".lake/packages",
        "packages": [],
        "name": "PParabolicComparatorReplay",
        "lakeDir": ".lake",
        "fixedToolchain": True,
    }
    lakefile = (
        'name = "PParabolicComparatorReplay"\n'
        'version = "0.1.0"\n'
        "\n[leanOptions]\n"
        "autoImplicit = false\n"
        "relaxedAutoImplicit = false\n"
        "\n[[lean_lib]]\n"
        f'name = "{surface}"\n'
        f'globs = ["{surface}.+"]\n'
    )

    package_entries: list[dict[str, object]] = []
    for index, artifact_dir in enumerate(dict.fromkeys(artifact_dirs)):
        package_name = f"artifact_{index}"
        package_relative = Path("artifacts") / package_name
        package = replay / package_relative
        package.mkdir(parents=True)
        library_dir = artifact_dir
        if artifact_dir == root_artifacts:
            # The authoring checkout's build tree can contain old Audit oleans.
            # Expose only the trusted production library from that tree.
            library_dir = package / "project-lib"
            library_dir.mkdir()
            for item in artifact_dir.iterdir():
                if item.name == "PParabolic" or item.name.startswith("PParabolic."):
                    (library_dir / item.name).symlink_to(
                        item, target_is_directory=item.is_dir()
                    )
        (package / "lakefile.toml").write_text(
            f'name = "{package_name}"\n'
            f"leanLibDir = {json.dumps(str(library_dir))}\n",
            encoding="utf-8",
        )
        package_manifest = {**manifest_base, "name": package_name}
        (package / "lake-manifest.json").write_text(
            json.dumps(package_manifest) + "\n", encoding="utf-8"
        )
        package_entries.append(
            {
                "type": "path",
                "scope": "",
                "name": package_name,
                "manifestFile": "lake-manifest.json",
                "inherited": False,
                "dir": package_relative.as_posix(),
                "configFile": "lakefile.toml",
            }
        )
        lakefile += (
            "\n[[require]]\n"
            f'name = "{package_name}"\n'
            f"path = {json.dumps(str(package_relative))}\n"
        )

    (replay / "lakefile.toml").write_text(lakefile, encoding="utf-8")
    manifest_base["packages"] = package_entries
    (replay / "lake-manifest.json").write_text(
        json.dumps(manifest_base, indent=2) + "\n", encoding="utf-8"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--artifact-root", type=Path, required=True)
    parser.add_argument("--surface", choices=("Audit", "PParabolicPalomar"), default="Audit")
    parser.add_argument("--group", required=True)
    parser.add_argument("--replay", type=Path, required=True)
    args = parser.parse_args()

    source_root = args.source_root.resolve(strict=True)
    artifact_root = args.artifact_root.resolve(strict=True)
    replay = args.replay.resolve(strict=True)
    if not (artifact_root / "lean-toolchain").is_file():
        fail("artifact root has no lean-toolchain file")
    lean_sysroot = lake_environment(artifact_root)
    make_replay_project(
        source_root, artifact_root, args.surface, args.group, replay, lean_sysroot,
    )
    print(f"Prepared fresh replay project for {args.group}: {replay}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RuntimeError, ValueError) as exc:
        print(f"prepare_comparator_replay.py: {exc}", file=sys.stderr)
        raise SystemExit(2)
