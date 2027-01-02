#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
case "$*" in
  ""|--replay|--fresh) ;;
  *) echo 'usage: bash scripts/verify.sh [--replay|--fresh]' >&2; exit 2 ;;
esac
python3 recheck.py --sources-only
lake build SEDC
lake env lean -DwarningAsError=true SEDC.lean
lake env lean -DwarningAsError=true checks/Audit.lean
if [[ $# == 1 ]]; then
  lake env python3 recheck.py "$1"
fi
