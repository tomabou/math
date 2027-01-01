#!/usr/bin/env bash
# Compile each language by itself, under the submission name main.tex.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-both}" in
  en) languages=(en) ;;
  ja) languages=(ja) ;;
  both) languages=(en ja) ;;
  *) echo 'Usage: bash scripts/check-paper.sh [en|ja|both]' >&2; exit 2 ;;
esac
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
for edition in "${languages[@]}"; do
  name=main
  if [[ $edition == ja ]]; then name=main-ja; fi
  mkdir -p "$scratch/$edition"
  cp "paper/$name.tex" "$scratch/$edition/main.tex"
  (
    cd "$scratch/$edition"
    for pass in 1 2 3; do
      if ! pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
          -file-line-error main.tex > "pass-$pass.txt"; then
        tail -40 "pass-$pass.txt" >&2
        exit 1
      fi
    done
    if LC_ALL=C grep -aE 'Warning|Overfull|Missing character' main.log; then exit 1; fi
    LC_ALL=C sed -nE 's/^\\newlabel\{([^}]*)\}\{\{([^}]*)\}\{([^}]*)\}.*/\1 \2 \3/p; /^\\bibcite/p' \
      main.aux > labels.txt
    printf '%s ' "$edition"
    grep -a 'Output written' main.log
  )
done
if (( ${#languages[@]} == 2 )); then
  diff -u "$scratch/en/labels.txt" "$scratch/ja/labels.txt"
  echo 'All label numbers, page references and citation numbers agree.'
fi
