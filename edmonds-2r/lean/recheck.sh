#!/usr/bin/env bash
# Run from any directory after fetching the pinned mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
export LC_COLLATE=C
# Keep simultaneous imports of mathlib bounded on many-core machines.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

lake env lean --version
lake build

modules=()
for source in *.lean; do
    modules+=("${source%.lean}")
done
printf 'Replaying %d project modules in the kernel.\n' "${#modules[@]}"
lake env leanchecker --verbose "${modules[@]}"

printf '\nMain theorem dependencies\n'
lake env lean -DwarningAsError=true Edmonds.lean

# The independent reference computations are only used in these tests.
# Use separate interpreter processes for the short and two-variable runs.
printf '\nExecution checks\n'
lake env lean --run RTests.lean
lake env lean --run RTests.lean two
printf 'All checks passed.\n'
