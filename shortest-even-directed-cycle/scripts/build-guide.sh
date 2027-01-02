#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../paper"
for pass in 1 2; do
  xelatex -no-shell-escape -interaction=nonstopmode -file-line-error -halt-on-error guide-ja.tex
done
if grep -E 'undefined (references|citations)|Rerun to get|multiply defined|Overfull|Missing character' guide-ja.log; then
  exit 1
fi
