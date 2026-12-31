#!/usr/bin/env bash
# Rebuild the proof and replay the kernel. Use --cached to skip cache download.
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ $# -gt 1 || (${1:-} != "" && ${1:-} != --cached) ]]; then
  echo 'Usage: bash verify.sh [--cached]' >&2
  exit 2
fi
if [[ -f SHA256SUMS ]]; then
  echo "Checking file digests"
  sha256sum --quiet -c SHA256SUMS
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if [[ ${1:-} != --cached ]]; then
  lake exe cache get
fi
echo "== Rank2 build =="
lake build Rank2
for name in Audit Integrity Erasure Examples; do
  echo "== Rank2 $name =="
  lake env lean "$name.lean"
done
echo "== Rank2 kernel =="
lake env leanchecker --fresh -v Rank2
echo "== Rank2 verified =="

