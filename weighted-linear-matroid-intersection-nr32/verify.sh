#!/usr/bin/env bash
# Run from any directory. Keep compilation memory manageable by default.
set -euo pipefail
cd -- "$(dirname -- "$0")"
# Resolve imports only through this project's pinned Lake environment.
unset LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

sha256sum --check --quiet SHA256SUMS
lean --version

# Only request mathlib modules actually used by the sources and their imports.
mapfile -t modules < <(
  find WLMI OAI WLMI.lean -name '*.lean' -type f \
    -exec awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' {} + | LC_ALL=C sort -u
)
(( ${#modules[@]} > 0 ))
lake exe cache get "${modules[@]}"
lake build WLMI
lake env lean Audit.lean
