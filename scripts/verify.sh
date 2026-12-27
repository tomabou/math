#!/usr/bin/env bash
# Build the Lean project, inspect the dependencies, test the public theorem and replay the matching declarations.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build GeneralMatching
lake env lean -DwarningAsError=true Statement.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true examples/OneRun.lean
lake env lean -DwarningAsError=true --run Replay.lean
