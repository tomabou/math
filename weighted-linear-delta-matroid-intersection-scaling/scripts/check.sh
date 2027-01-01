#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ $# == 1 && $1 == --sources ]]; then
    if command -v sha256sum >/dev/null; then
        sha256sum -c --quiet SHA256SUMS
    else
        shasum -a 256 -c --quiet SHA256SUMS
    fi
    echo "Proof input hashes verified."
else
    exec bash verify.sh "$@"
fi
