#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../paper"
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -file-line-error -halt-on-error main-ja.tex
done
if grep -E 'undefined (references|citations)|Rerun to get|multiply defined|Overfull|Missing character' main-ja.log; then
  exit 1
fi
