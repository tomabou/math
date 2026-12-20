#!/usr/bin/env bash
# Run from a fresh checkout with elan and Git on PATH.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --no-cache ) ]]; then
  printf 'Usage: bash scripts/verify.sh [--no-cache]\n' >&2
  exit 2
fi

lake --version
if [[ $# -eq 0 ]]; then
  # Fetch only direct mathlib imports and their transitive dependencies.
  # This project uses a single module name per import line.
  imports=()
  while IFS= read -r module; do
    imports+=("$module")
  done < <(awk '$1 == "import" && $2 ~ /^Mathlib[.]/ { print $2 }' LDMI/*.lean | LC_ALL=C sort -u)
  lake exe cache get "${imports[@]}"
fi

lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean

# Lean 4.28 treats a target as a prefix. Replaying the whole prefix in one
# invocation can exhaust memory even with a single worker thread.
export LEAN_NUM_THREADS=1
if ! printf 'import LDMI.Main\n' | cmp -s - LDMI.lean; then
  printf 'Expected LDMI.lean to contain only the import of LDMI.Main.\n' >&2
  exit 1
fi

# Check the import-only root once using the exact single-module procedure.
# This helper is generated locally and is never imported by the library.
replay_dir="$(mktemp -d LDMIReplayXXXXXXXX)"
trap 'rm -f "$replay_dir/ReplayRoot.lean"; rmdir "$replay_dir"' EXIT
cat > "$replay_dir/ReplayRoot.lean" <<'LEAN'
import LeanChecker

#eval replayFromImports `LDMI
LEAN
printf 'Replaying the root module LDMI\n'
lake env lean -DautoImplicit=false -DwarningAsError=true "$replay_dir/ReplayRoot.lean"

# Separate the large definitional equality from the remaining modules.
lake env leanchecker -v LDMI.Uniform
group=()
for source in LDMI/*.lean; do
  if [[ "$source" == LDMI/Uniform.lean ]]; then continue; fi
  module="${source#LDMI/}"
  group+=("LDMI.${module%.lean}")
  if (( ${#group[@]} == 8 )); then
    lake env leanchecker -v "${group[@]}"
    group=()
  fi
done
if (( ${#group[@]} )); then
  lake env leanchecker -v "${group[@]}"
fi
