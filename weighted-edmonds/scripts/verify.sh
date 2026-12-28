#!/usr/bin/env bash
# Run after fetching the pinned Mathlib dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build WeightedEdmonds Mathlib.Algebra.Field.ZMod Mathlib.Algebra.Polynomial.Laurent
for source in WeightedEdmonds.lean checks/Audit.lean checks/Witness.lean; do
  lake env lean -DwarningAsError=true "$source"
done
if [[ ${1:-} == --replay ]]; then
  lake env python3 recheck.py --replay
elif [[ $# != 0 ]]; then
  echo 'usage: bash scripts/verify.sh [--replay]' >&2
  exit 2
fi
