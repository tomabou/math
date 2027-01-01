#!/usr/bin/env bash
# Run from a trusted checkout. The plain form skips the full kernel replay.
set -euo pipefail
cd -- "$(dirname -- "$0")"
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
usage() {
  printf '%s\n' 'Usage: bash replay.sh [--check | --release]' \
    '  --check      Verify the source inventory without running Lean.' \
    '  (no flag)    Check sources, build, run the expanded audit and examples.' \
    '  --release    Also replay WLMI and all imports in a fresh Lean kernel.'
}
if (( $# > 1 )); then usage >&2; exit 2; fi
case "${1:-}" in
  -h|--help) usage; exit 0 ;;
  ''|--check|--release) ;;
  *) usage >&2; exit 2 ;;
esac

python3 -B scripts/check.py
if [[ "${1:-}" == --check ]]; then exit 0; fi
bash verify.sh
python3 -B scripts/check.py --dependencies
lake env lean tests/EdgeCases.lean
lake env lean tests/RationalCases.lean
printf '%s\n' 'Expanded statement, audit and edge cases passed.'
if [[ "${1:-}" == --release ]]; then
  lake env leanchecker -v --fresh WLMI
  printf '%s\n' 'Fresh kernel replay passed.'
fi
sha256sum --check --quiet SHA256SUMS
