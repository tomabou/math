#!/usr/bin/env bash
# Run in the unpacked proof with bash scripts/replay15.sh.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

cache=false
kernel=false
for option in "$@"; do
  case "$option" in
    --cache) cache=true ;;
    --kernel) kernel=true ;;
    *) echo "usage: bash scripts/replay15.sh [--cache] [--kernel]" >&2; exit 2 ;;
  esac
done

if [[ -e checks15/proof-inputs.sha256 ]]; then
  sha256sum --check --quiet checks15/proof-inputs.sha256
fi
if [[ -e SHA256SUMS15 ]]; then
  sha256sum --check --quiet SHA256SUMS15
fi
if "$cache"; then
  lake exe cache get
fi
lake build NR15 Elementary15 NR53.OperationAudit NR53.ReadReserve
for audit in Audit15 ElementaryAudit15 AllAxioms15 Ghost15 ScalarAudit15 NaturalLog15 Execution15 Independence15 Worked15 Scope15; do
  lake env lean -DautoImplicit=false "$audit.lean"
done
# Inspect compiled declaration dependencies. The last two columns in
# the inventory are descriptions, separate from the checked keys.
NR15_INTEGERS=1 lake env lean -DautoImplicit=false ProofTrace15.lean |
  python3 scripts/check-integers15.py
if "$kernel"; then
  lake env leanchecker --fresh -v Elementary15
fi
