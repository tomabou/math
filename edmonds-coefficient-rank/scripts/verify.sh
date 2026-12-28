#!/usr/bin/env bash
# Build every module, audit the axiom set, and replay the project in the kernel.
set -euo pipefail
cd "$(dirname "$0")/.."

cache=0
fresh=0
for option in "$@"; do
  case "$option" in
    --cache) cache=1 ;;
    --fresh) fresh=1 ;;
    --help|-h)
      echo "Usage: bash scripts/verify.sh [--cache] [--fresh]"
      echo "  --cache  Try to fetch the required mathlib artifacts before building"
      echo "  --fresh  Also replay Main and its dependencies in an empty environment"
      exit 0 ;;
    *) echo "Unknown option $option" >&2; exit 2 ;;
  esac
done

# Keep unrelated compiled modules outside Lake's search paths.
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
if ((cache)); then
  imports=()
  while IFS= read -r name; do
    imports+=("$name")
  done < <(awk '/^import Mathlib[.]/ {print $2}' ./*.lean | LC_ALL=C sort -u)
  if ! lake exe cache get "${imports[@]}"; then
    echo "The cache was unavailable. Continuing with a source build." >&2
  fi
fi

lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
# Show the full types only when a cross-reference fails.
if ! names=$(lake env lean -DwarningAsError=true scripts/CheckNames.lean 2>&1); then
  printf '%s\n' "$names" >&2
  exit 1
fi
echo "Checked $(grep -c '^#check ' scripts/CheckNames.lean) declaration names from the paper and guides."

modules=()
for source in *.lean; do
  modules+=("${source%.lean}")
done
# Each replay loads a separate import environment. Keep memory use bounded.
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose "${modules[@]}"
if ((fresh)); then
  lake env leanchecker --fresh --verbose Main
fi
echo "All verification steps passed."
