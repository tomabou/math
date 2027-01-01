#!/usr/bin/env bash
# Run from any directory. --no-cache skips fetching precompiled mathlib artifacts.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != --no-cache ) ]]; then
    echo "Usage: bash scripts/verify.sh [--no-cache]" >&2
    exit 2
fi
python3 scripts/check-source.py
lean --version
if [[ $# -eq 0 ]]; then
    # Only the 25 direct mathlib imports and their transitive dependencies.
    modules=()
    while IFS= read -r name; do modules+=("$name"); done < <(
        awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' Delta/*.lean | sort -u
    )
    lake exe cache get "${modules[@]}"
fi
lake --wfail build Delta
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Regression.lean
printf '%s\n' "Regression checks passed."
# The Lean 4.37.1 checker takes a module prefix. Serial replay limits peak RAM.
LEAN_NUM_THREADS=1 lake env leanchecker --verbose Delta
python3 scripts/check-source.py
printf '%s\n' "Build, axiom audit, regression checks and kernel replay passed."
