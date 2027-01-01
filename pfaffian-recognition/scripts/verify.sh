#!/usr/bin/env bash
# Run at the project root or by path from any directory.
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
      echo '  --cache  Get the mathlib cache before building'
      echo '  --fresh  Also replay the transitive imports from an empty kernel environment'
      exit 0 ;;
    *) printf 'Unknown option %s\n' "$option" >&2; exit 2 ;;
  esac
done
for project in ../edmonds-coefficient-rank ../determinant-sum-pit; do
  if [[ ! -f "$project/lakefile.toml" ]]; then
    printf 'Missing %s. Use a checkout of tomabou/math with all three projects.\n' "$project" >&2
    exit 1
  fi
done
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake env lean --version
if (( cache )); then
  export MATHLIB_CACHE_GET_URL="${MATHLIB_CACHE_GET_URL:-https://cache.mathlib.org/mathlib4}"
  imports=()
  while IFS= read -r name; do
    imports+=("$name")
  done < <(awk '/^import Mathlib[.]/ {print $2}' ./*.lean PfaffianRecognition/*.lean \
    ../edmonds-coefficient-rank/*.lean ../determinant-sum-pit/*.lean | LC_ALL=C sort -u)
  if ! lake exe cache get "${imports[@]}"; then
    echo 'The cache was unavailable. Continuing with a source build.' >&2
  fi
fi
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/Examples.lean
modules=(PfaffianRecognition)
for source in PfaffianRecognition/*.lean; do
  name="${source%.lean}"
  modules+=("${name//\//.}")
done
export LEAN_NUM_THREADS=1
lake env leanchecker --verbose "${modules[@]}"
if (( fresh )); then
  lake env leanchecker --fresh --verbose PfaffianRecognition
fi
echo 'All verification steps passed.'
