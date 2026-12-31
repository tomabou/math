#!/usr/bin/env bash
# Compare source hashes, build each selected Lake project and replay its main module.
set -euo pipefail
cd "$(dirname "$0")/.."

usage() {
  echo "Usage: bash scripts/check.sh [both|arithmetic|word] [--sources|--fresh]" >&2
  exit 2
}

if (( $# > 2 )); then usage; fi
target=both
mode=main
if (( $# )); then
  case "$1" in
    both|arithmetic|word) target="$1"; shift ;;
    --sources|--fresh) ;;
    *) usage ;;
  esac
fi
if (( $# )); then
  case "$1" in
    --sources) mode=sources ;;
    --fresh) mode=fresh ;;
    *) usage ;;
  esac
  shift
fi
if (( $# )); then usage; fi

check_parity_project() (
  cd "$1"
  main="$2"
  printf 'Checking %s\n' "$main"
  sha256sum --quiet -c sources.sha256
  printf 'Source hashes match for %s\n' "$main"
  if [[ "$mode" == sources ]]; then exit 0; fi
  lake --rehash build
  lake env lean -R Lean -j1 -DwarningAsError=true "Lean/$main.lean"
  lake env leanchecker -v "$main"
  if [[ "$mode" == fresh ]]; then
    lake env leanchecker -v --fresh "$main"
  fi
  printf 'Replay succeeded for %s\n' "$main"
)

if [[ "$target" != word ]]; then
  check_parity_project . PortEpochWeightedParityMain
fi
if [[ "$target" != arithmetic ]]; then
  check_parity_project word-ram WordCPUMain
fi
