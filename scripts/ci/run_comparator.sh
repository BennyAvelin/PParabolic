#!/usr/bin/env bash
set -Eeuo pipefail

if (( $# < 1 )); then
  echo "Usage: scripts/ci/run_comparator.sh OUTPUT_DIRECTORY [COMPARATOR_CONFIG ...]" >&2
  exit 2
fi
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
mkdir -p "$1"
output=$(realpath -e -- "$1")
shift

: "${COMPARATOR_SOURCE:?set COMPARATOR_SOURCE to the pinned Comparator checkout}"
comparator=$(realpath -e -- "$COMPARATOR_SOURCE")
pin=3927ad383f208ae977c340a91c48ac9b497d2097
for tool in bwrap elan python3; do
  command -v "$tool" >/dev/null
done
test "$(git -C "$comparator" rev-parse HEAD)" = "$pin"
git -C "$comparator" diff --quiet "$pin" -- Comparator/{Util,Axioms,Compare}.lean
LAKE_BIN=$(realpath -e -- "$(elan which lake)")
toolchain=$(dirname "$(dirname "$LAKE_BIN")")
export LAKE_BIN PATH="$toolchain/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH

python3 scripts/ci/check_release.py
if (( $# == 0 )); then
  set -- Audit/*/comparator.json PParabolicPalomar/*/comparator.json
fi

scratch=$(mktemp -d "$output/.comparator.XXXXXX")
cleanup() {
  python3 -c 'import shutil, sys; shutil.rmtree(sys.argv[1])' "$scratch"
}
trap cleanup EXIT

# Keep host home directories, sockets, and credentials outside the sandbox.
# The build artifacts are inputs. Only the scratch directory is writable.
sandbox=(
  bwrap --unshare-all --die-with-parent --new-session
  --ro-bind /usr /usr --ro-bind /lib /lib --ro-bind /bin /bin
  --ro-bind-try /lib64 /lib64 --ro-bind-try /etc/ld.so.cache /etc/ld.so.cache
  --dev /dev --proc /proc --tmpfs /tmp
  --ro-bind "$toolchain" "$toolchain"
  --bind "$scratch" "$scratch"
  --clearenv --setenv PATH "$toolchain/bin:/usr/bin:/bin"
  --setenv HOME /tmp --setenv LAKE_ARTIFACT_CACHE false
)
artifact_path=$("$LAKE_BIN" env printenv LEAN_PATH)
IFS=: read -r -a artifact_dirs <<< "$artifact_path"
for artifact in "${artifact_dirs[@]}"; do
  [[ -d "$artifact" ]] || continue
  sandbox+=(--ro-bind "$artifact" "$artifact")
done

{
  cat <<'LEAN'
import Lean
import LeanExport.Parse

namespace Export
abbrev ExportedEnv := LeanExport.ExportedEnv
end Export
LEAN
  for source in Util Axioms Compare; do
    sed '/^import /d' "$comparator/Comparator/$source.lean"
  done
  cat <<'LEAN'

open Lean

structure ReplayConfig where
  theorem_names : Array String
  definition_names : Option (Array String) := none
  permitted_axioms : Array String
  deriving FromJson

def main (args : List String) : IO Unit := do
  let [configPath, challengePath, solutionPath] := args
    | throw (IO.userError "Expected the configuration and the two export paths.")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile configPath))
  let config : ReplayConfig ← IO.ofExcept (fromJson? json)
  let theorems := config.theorem_names.map String.toName
  let definitions := (config.definition_names.getD #[]).map String.toName
  let axioms := config.permitted_axioms.map String.toName
  let load (path : String) : IO LeanExport.ExportedEnv :=
    IO.FS.withFile path .read fun handle => LeanExport.parseStream (.ofHandle handle)
  let challenge ← load challengePath
  let solution ← load solutionPath
  let primitives := #[`Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod,
    `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight,
    `String.ofList, `Char.ofNat, `List, `eagerReduce]
  IO.ofExcept (Comparator.compareAt challenge solution (theorems ++ axioms) definitions primitives)
  IO.println s!"Comparator.compareAt passed for {theorems}; {definitions.size} definition holes"
  IO.ofExcept (Comparator.checkAxioms solution theorems definitions axioms)
  IO.println s!"Comparator.checkAxioms passed with allowlist {axioms}"
LEAN
} > "$scratch/CompareExports.lean"
"${sandbox[@]}" --chdir "$scratch" -- lean -c CompareExports.c CompareExports.lean
"${sandbox[@]}" --chdir "$scratch" -- leanc -O2 -o compare-exports CompareExports.c \
  "$toolchain/lib/lean/libLeanExport.a"
sha256sum "$toolchain/bin/"{lean,lake,leanexport,leanchecker,con-ron} "$scratch/compare-exports" \
  > "$output/tool-sha256.txt"

primitives=(Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce)
status=0
for config in "$@"; do
  if [[ ! "$config" =~ ^(Audit|PParabolicPalomar)/([[:alnum:]_]+)/comparator\.json$ || ! -f "$config" ]]; then
    echo "Invalid comparator configuration path $config" >&2
    exit 2
  fi
  surface=${BASH_REMATCH[1]}
  group=${BASH_REMATCH[2]}
  result="$output/$surface/$group"
  mkdir -p "$result"
  replay=$(mktemp -d "$scratch/$group.XXXXXX")
  python3 scripts/ci/prepare_comparator_replay.py \
    --source-root "$root" --artifact-root "$root" --surface "$surface" \
    --group "$group" --replay "$replay" > "$result/preparation.log" 2>&1
  declare -a targets=()
  python3 - "$replay/$config" "$replay/targets" <<'CONFIG'
import json
from pathlib import Path
import sys

config_path, targets_path = map(Path, sys.argv[1:])
config = json.loads(config_path.read_text())
targets = config["theorem_names"] + config.get("definition_names", []) + config["permitted_axioms"]
targets_path.write_text("\n".join(targets) + "\n")

CONFIG
  mapfile -t targets < "$replay/targets"
  printf 'phase\twall_seconds\tmax_rss_kib\texit\n' > "$result/phases.tsv"

  phase() {
    local name=$1
    shift
    local exit_status=0
    echo "$surface/$group $name"
    local timing="$replay/$name.time"
    "${sandbox[@]}" --chdir "$replay" -- \
      /usr/bin/time -q -f "$name\t%e\t%M\t%x" -o "$timing" "$@" \
      > "$result/$name.log" 2>&1 || exit_status=$?
    if [[ -f "$timing" ]]; then
      cat "$timing" >> "$result/phases.tsv"
    else
      printf '%s\tunknown\tunknown\t%s\n' "$name" "$exit_status" >> "$result/phases.tsv"
    fi
    return "$exit_status"
  }

  verify() {
    local kind
    for kind in Challenge Solution; do
      phase "build-$kind" lake build "$surface.$group.$kind" || return "$?"
      phase "export-$kind" bash -c 'output=$1; shift; exec "$@" > "$output.ndjson"' _ "$kind" \
        lake env leanexport "$surface.$group.$kind" -- "${targets[@]}" "${primitives[@]}" || return "$?"
      sha256sum "$replay/$kind.ndjson" > "$result/$kind.sha256"
      stat -c '%s' "$replay/$kind.ndjson" > "$result/$kind.bytes"
    done
    phase match env "LD_LIBRARY_PATH=$toolchain/lib/lean" "$scratch/compare-exports" \
      "$config" Challenge.ndjson Solution.ndjson || return "$?"
    phase lean-kernel leanchecker --from-export Solution.ndjson || return "$?"
    phase con-ron con-ron --verified --jobs=16 --progress=10s Solution.ndjson
  }

  group_status=0
  verify || group_status=$?
  printf '%s\n' "$group_status" > "$result/exit-status.txt"
  python3 -c 'import shutil, sys; shutil.rmtree(sys.argv[1])' "$replay"
  if (( group_status != 0 )); then
    status=1
  fi
done
exit "$status"
