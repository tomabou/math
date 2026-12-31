#!/usr/bin/env bash
# Run from any directory with bash scripts/replay.sh.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
sha256sum --check --quiet checks/proof-inputs.sha256
lake exe cache get
lake build NR53
lake env lean Audit.lean
lake env lean AllAxioms.lean
lake env lean ProofTrace.lean
lake env lean Examples.lean
lake env leanchecker --fresh -v NR53.Main
lake env leanchecker --fresh -v NR53
