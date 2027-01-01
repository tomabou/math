#!/usr/bin/env bash
# Fetch the mathlib cache for the direct imports and their transitive dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
modules=()
while IFS= read -r module || [[ -n "$module" ]]; do
  if [[ -n "$module" ]]; then modules+=("$module"); fi
done < MathlibImports.txt
lake exe cache get "${modules[@]}"
