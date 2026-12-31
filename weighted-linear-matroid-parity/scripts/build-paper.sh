#!/usr/bin/env bash
# Build each source by itself. Write all products below build/paper/.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then
  echo "Usage: bash scripts/build-paper.sh [both|en|ja]" >&2
  exit 2
fi
lang=both
if (( $# )); then lang=$1; fi
case "$lang" in
  both|en|ja) ;;
  *) echo "Usage: bash scripts/build-paper.sh [both|en|ja]" >&2; exit 2 ;;
esac

build_parity_paper() (
  base="$1"
  engine="$2"
  dir="build/paper/$base"
  mkdir -p "$dir"
  cp "paper/$base.tex" "$dir/"
  cd "$dir"
  for pass in 1 2 3; do
    "$engine" -no-shell-escape -interaction=nonstopmode -halt-on-error \
      -file-line-error "$base.tex" > "pass-$pass.log" || {
        tail -n 36 "pass-$pass.log" >&2
        exit 1
      }
  done
  if grep -E 'LaTeX Warning: (Citation|Reference|There were undefined)|Overfull \\[hv]box|Missing character:|Label\(s\) may have changed' "$base.log"; then
    echo "Check $dir/$base.log" >&2
    exit 1
  fi
  printf 'Built %s/%s.pdf\n' "$dir" "$base"
)

if [[ "$lang" != ja ]]; then build_parity_paper main pdflatex; fi
if [[ "$lang" != en ]]; then build_parity_paper main-ja lualatex; fi
