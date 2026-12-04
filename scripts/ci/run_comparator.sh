#!/usr/bin/env bash
set -Eeuo pipefail

usage() {
  echo "Usage: scripts/ci/run_comparator.sh OUTPUT_DIRECTORY" >&2
  exit 2
}

[[ $# -eq 1 ]] || usage

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$repo_root"

[[ "$(uname -s)" == Linux ]] || { echo "The comparator runner requires Linux" >&2; exit 2; }
[[ "$(id -u)" -ne 0 ]] || { echo "Run the comparator as a non-root user" >&2; exit 2; }
command -v systemd-run >/dev/null || { echo "systemd-run is required" >&2; exit 2; }
command -v elan >/dev/null || { echo "Elan is required to resolve the selected Lean toolchain" >&2; exit 2; }
command -v realpath >/dev/null || { echo "realpath is required" >&2; exit 2; }
command -v sha256sum >/dev/null || { echo "sha256sum is required" >&2; exit 2; }
command -v python3 >/dev/null || { echo "Python 3 is required" >&2; exit 2; }
[[ -x /usr/bin/time ]] || { echo "GNU /usr/bin/time is required to record peak memory" >&2; exit 2; }

: "${COMPARATOR_BIN:?set COMPARATOR_BIN to the pinned comparator executable}"
: "${COMPARATOR_LEAN4EXPORT:?set COMPARATOR_LEAN4EXPORT to the pinned lean4export executable}"
: "${COMPARATOR_NANODA:?set COMPARATOR_NANODA to the pinned NanoDa executable}"
: "${COMPARATOR_LANDRUN:?set COMPARATOR_LANDRUN to Audit/landrun-argv-shim.sh}"
: "${LANDRUN_REAL:?set LANDRUN_REAL to the pinned Landrun executable}"

resolve_executable() {
  local name="$1"
  local candidate="$2"
  if [[ "$candidate" != /* ]]; then
    candidate="$repo_root/$candidate"
  fi
  [[ -x "$candidate" ]] || { echo "Required executable is missing or not executable: $name" >&2; exit 2; }
  realpath -e -- "$candidate"
}

COMPARATOR_BIN="$(resolve_executable COMPARATOR_BIN "$COMPARATOR_BIN")"
COMPARATOR_LEAN4EXPORT="$(resolve_executable COMPARATOR_LEAN4EXPORT "$COMPARATOR_LEAN4EXPORT")"
COMPARATOR_NANODA="$(resolve_executable COMPARATOR_NANODA "$COMPARATOR_NANODA")"
COMPARATOR_LANDRUN="$(resolve_executable COMPARATOR_LANDRUN "$COMPARATOR_LANDRUN")"
LANDRUN_REAL="$(resolve_executable LANDRUN_REAL "$LANDRUN_REAL")"
LAKE_BIN="$(realpath -e "$(elan which lake)")"
LEAN_BIN="$(realpath -e "$(elan which lean)")"
TOOLCHAIN_BIN="$(dirname "$LAKE_BIN")"
[[ "$(dirname "$LEAN_BIN")" == "$TOOLCHAIN_BIN" ]] || {
  echo "Elan resolved lake and lean from different toolchain directories" >&2
  exit 2
}
LAKE_VERSION="$("$LAKE_BIN" --version)"
LEAN_VERSION="$("$LEAN_BIN" --version)"
export LAKE_BIN LEAN_BIN TOOLCHAIN_BIN
export PATH="$TOOLCHAIN_BIN:$PATH"

systemd-run --user --wait --pipe --property=RestrictAddressFamilies=~AF_UNIX -- /usr/bin/true >/dev/null
python3 scripts/ci/check_release.py

output_dir="$1"
if [[ "$output_dir" != /* ]]; then
  output_dir="$repo_root/$output_dir"
fi
mkdir -p "$output_dir"

shopt -s nullglob
configs=(Audit/*/comparator.json)
shopt -u nullglob
if [[ ${#configs[@]} -eq 0 ]]; then
  echo "No Audit/*/comparator.json configurations were found" >&2
  exit 1
fi

export COMPARATOR_BIN COMPARATOR_LEAN4EXPORT COMPARATOR_NANODA COMPARATOR_LANDRUN LANDRUN_REAL
toolchain="$(<lean-toolchain)"
status=0

for config in "${configs[@]}"; do
  group="$(basename "$(dirname "$config")")"
  log="$output_dir/$group.log"
  receipt="$output_dir/$group.json"
  stats_file="$output_dir/.$group.time"
  # Invalidate any previous attempt before preparation can fail.
  rm -f -- "$log" "$receipt" "$stats_file"
  replay_dir="$(mktemp -d "$output_dir/.$group.replay.XXXXXX")"
  temp_dir="$replay_dir/tmp"
  start_epoch="$(date +%s)"

  set +e
  python3 scripts/ci/prepare_comparator_replay.py \
    --source-root "$repo_root" --artifact-root "$repo_root" \
    --group "$group" --replay "$replay_dir" 2>&1 | tee "$log"
  prepare_pipeline=("${PIPESTATUS[@]}")
  set -e
  preparation_status="${prepare_pipeline[0]:-1}"
  log_status="${prepare_pipeline[1]:-1}"
  comparator_status="not-run"
  wall_seconds="unknown"
  peak_memory_kb="unknown"

  if [[ "$preparation_status" -eq 0 ]]; then
    echo "Running comparator group $group"

    set +e
    systemd-run --user --wait --pipe \
      --property=RestrictAddressFamilies=~AF_UNIX \
      -E "PATH=$PATH" \
      -E "LEAN_PATH=" \
      -E "TMPDIR=$temp_dir" \
      -E "COMPARATOR_BIN=$COMPARATOR_BIN" \
      -E "COMPARATOR_LEAN4EXPORT=$COMPARATOR_LEAN4EXPORT" \
      -E "COMPARATOR_NANODA=$COMPARATOR_NANODA" \
      -E "COMPARATOR_LANDRUN=$COMPARATOR_LANDRUN" \
      -E "LANDRUN_REAL=$LANDRUN_REAL" \
      --working-directory "$replay_dir" -- \
      /usr/bin/time -f '%e\t%M' -o "$stats_file" \
        "$LAKE_BIN" env "$COMPARATOR_BIN" "Audit/$group/comparator.json" 2>&1 | tee -a "$log"
    pipeline_status=("${PIPESTATUS[@]}")
    set -e

    comparator_status="${pipeline_status[0]:-1}"
    log_status="${pipeline_status[1]:-1}"
    timing="$(python3 - "$stats_file" <<'PY'
from pathlib import Path
import re
import sys

path = Path(sys.argv[1])
if path.is_file():
    for line in reversed(path.read_text(encoding="utf-8", errors="replace").splitlines()):
        match = re.fullmatch(r"([0-9]+(?:\.[0-9]+)?)\t([0-9]+)", line.strip())
        if match:
            print(f"{match.group(1)}\t{match.group(2)}")
            break
    else:
        print("unknown\tunknown")
else:
    print("unknown\tunknown")
PY
)"
    wall_seconds="${timing%%$'\t'*}"
    peak_memory_kb="${timing#*$'\t'}"
  fi

  end_epoch="$(date +%s)"
  rm -f -- "$stats_file"

  receipt_status=0
  python3 - "$receipt" "$group" "$config" "$preparation_status" "$comparator_status" "$log_status" \
    "$start_epoch" "$end_epoch" "$wall_seconds" "$peak_memory_kb" "$toolchain" \
    "$LAKE_BIN" "$LEAN_BIN" "$LAKE_VERSION" "$LEAN_VERSION" \
    "$COMPARATOR_BIN" "$COMPARATOR_LEAN4EXPORT" \
    "$COMPARATOR_NANODA" "$COMPARATOR_LANDRUN" "$LANDRUN_REAL" <<'PY' || receipt_status=$?
import hashlib
import json
from pathlib import Path
import re
import sys

(
    receipt, group, config, preparation_status, comparator_status, log_status, started, finished,
    wall, peak, toolchain, lake, lean, lake_version, lean_version,
    comparator, exporter, nanoda, shim, landrun,
) = sys.argv[1:]
preparation_status = int(preparation_status)
comparator_status = None if comparator_status == "not-run" else int(comparator_status)
log_status = int(log_status)
exit_status = 0 if preparation_status == 0 and comparator_status == 0 and log_status == 0 else 1


def identity(executable):
    path = Path(executable).resolve(strict=True)
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    return {"path": str(path), "sha256": digest}


payload = {
    "group": group,
    "config": config,
    "preparation_exit_status": preparation_status,
    "comparator_exit_status": comparator_status,
    "log_exit_status": log_status,
    "exit_status": exit_status,
    "result": "PASS" if exit_status == 0 else "FAIL",
    "started_unix_seconds": int(started),
    "finished_unix_seconds": int(finished),
    "wall_seconds": wall,
    "peak_memory_kb": peak,
    "expected_revisions": {
        "lean_toolchain": toolchain,
        "comparator": "3927ad383f208ae977c340a91c48ac9b497d2097",
        "lean4export": "15f6055e299ad5b89345e533cc2192f4cc00f659",
        "landrun": "62823c05e58ec22c1f91b4c8468318c1f97f2d32",
        "nanoda_lib": "6ae1f0cd962f081f6c423454c5da729d841236a7",
    },
    "tool_executables": {
        "lake": identity(lake),
        "lean": identity(lean),
        "comparator": identity(comparator),
        "lean4export": identity(exporter),
        "nanoda": identity(nanoda),
        "landrun_shim": identity(shim),
        "landrun": identity(landrun),
    },
    "tool_versions": {"lake": lake_version, "lean": lean_version},
}

path = Path(receipt)
path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
record = json.loads(path.read_text(encoding="utf-8"))
def require(condition, message):
    if not condition:
        raise ValueError(message)


require(record == payload, "receipt did not round-trip")
require(
    record["exit_status"] == (
        0 if record["preparation_exit_status"] == 0
        and record["comparator_exit_status"] == 0
        and record["log_exit_status"] == 0 else 1
    ),
    "receipt exit status does not match preparation, comparator, and log results",
)
require(record["result"] == ("PASS" if record["exit_status"] == 0 else "FAIL"), "receipt result is inconsistent")
require(record["finished_unix_seconds"] >= record["started_unix_seconds"], "receipt time range is invalid")
require(re.fullmatch(r"[0-9]+(?:\.[0-9]+)?|unknown", record["wall_seconds"]), "receipt wall time is malformed")
require(re.fullmatch(r"[0-9]+|unknown", record["peak_memory_kb"]), "receipt memory value is malformed")
require(
    set(record["expected_revisions"]) == {
        "lean_toolchain", "comparator", "lean4export", "landrun", "nanoda_lib"
    },
    "receipt expected revisions are incomplete",
)
require(
    set(record["tool_executables"]) == {
        "lake", "lean", "comparator", "lean4export", "nanoda", "landrun_shim", "landrun"
    },
    "receipt executable identities are incomplete",
)
require(
    set(record["tool_versions"]) == {"lake", "lean"}
    and all(isinstance(version, str) and version for version in record["tool_versions"].values()),
    "receipt selected-toolchain versions are incomplete",
)
if record["result"] == "PASS":
    require(record["wall_seconds"] != "unknown" and record["peak_memory_kb"] != "unknown", "success receipt lacks timing")
for tool in record["tool_executables"].values():
    require(Path(tool["path"]).is_absolute(), "receipt executable path is not absolute")
    require(re.fullmatch(r"[0-9a-f]{64}", tool["sha256"]), "receipt executable hash is malformed")
print(f"PASS {record['result']} receipt {record['group']}: {path}")
PY

  python3 - "$replay_dir" <<'PY'
from pathlib import Path
import shutil
import sys
shutil.rmtree(Path(sys.argv[1]))
PY
  if [[ "$preparation_status" -ne 0 || "$comparator_status" == "not-run" || \
        "$comparator_status" -ne 0 || "$log_status" -ne 0 || "$receipt_status" -ne 0 ]]; then
    status=1
    echo "FAIL $group (preparation=$preparation_status, comparator=$comparator_status, log=$log_status, receipt=$receipt_status; log: $log, receipt: $receipt)" >&2
  else
    echo "PASS $group (log: $log, receipt: $receipt)"
  fi
done

exit "$status"
