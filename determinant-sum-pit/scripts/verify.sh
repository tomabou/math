#!/usr/bin/env bash
# In a checkout containing both Lean projects, replay all PIT modules.
set -euo pipefail
cd "$(dirname "$0")/.."
cache=0
fresh=0
for option in "$@"; do
  case "$option" in
    --cache) cache=1 ;;
    --fresh) fresh=1 ;;
    --help|-h)
      echo 'Usage: bash scripts/verify.sh [--cache] [--fresh]'
      echo '  --cache  Download the mathlib dependencies used by both projects'
      echo '  --fresh  Also replay all transitive imports in a fresh kernel'
      exit 0 ;;
    *) echo "Unknown option $option" >&2; exit 2 ;;
  esac
done
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake env lean --version
if ((cache)); then
  export MATHLIB_CACHE_GET_URL="${MATHLIB_CACHE_GET_URL:-https://cache.mathlib.org/mathlib4}"
  imports=()
  while IFS= read -r name; do
    imports+=("$name")
  done < <(awk '/^import Mathlib[.]/ {print $2}' ./*.lean ../edmonds-coefficient-rank/*.lean |
    LC_ALL=C sort -u)
  if ! lake exe cache get "${imports[@]}"; then
    echo 'The cache was unavailable. Continuing with a source build.' >&2
  fi
fi
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/Examples.lean
modules=()
for source in *.lean; do
  modules+=("${source%.lean}")
done
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose "${modules[@]}"
if ((fresh)); then
  lake env leanchecker --fresh --verbose DetSumPIT
fi
echo 'All verification steps passed.'
