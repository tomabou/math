#!/usr/bin/env bash
# Verify the distributed source, theorem and auxiliary execution checks.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
fresh=false
cache=false
for option in "$@"; do
    case "$option" in
        --fresh) fresh=true ;;
        --cache) cache=true ;;
        *) printf 'Usage: bash verify.sh [--cache] [--fresh]\n' >&2; exit 2 ;;
    esac
done

check_files() {
    if command -v sha256sum >/dev/null; then
        sha256sum -c --quiet "$1"
    else
        shasum -a 256 -c --quiet "$1"
    fi
}

if test -f SHA256SUMS; then
    check_files SHA256SUMS
fi
lake --version
lake env true

# Read the direct imports from both projects after Lake resolves the pins.
(
    cd .lake/packages/ldmi
    test "$(git rev-parse HEAD)" = 4bf4af0f4c5ce31640b2c1701b77401517dd2573
    check_files PROOF-SHA256SUMS
)
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 8f9d9cff6bd728b17a24e163c9402775d9e6a365
if "$cache"; then
    modules=()
    while IFS= read -r m; do
        modules+=("$m")
    done < <(
        find FastLDMI OAI .lake/packages/ldmi/LDMI -type f -name '*.lean' \
            -exec awk '$1 == "import" && $2 ~ /^Mathlib[.]/ { print $2 }' {} + |
            LC_ALL=C sort -u
    )
    test "${#modules[@]}" -gt 0
    lake exe cache get "${modules[@]}"
fi

lake build +FastLDMI +FastLDMI.ProofChecks
export LEAN_NUM_THREADS=1
lake env lean -j1 -DautoImplicit=false Audit.lean
lake env lean -j1 -DautoImplicit=false Checks.lean
lake env lean -j1 -DautoImplicit=false CostAudit.lean
lake env lean -j1 -DautoImplicit=false OperandAudit.lean
lake env lean -j1 -DautoImplicit=false PairAudit.lean
lake env lean -j1 -DautoImplicit=false GuardAudit.lean
if "$fresh"; then
    lake env leanchecker --fresh --verbose FastLDMI.ProofChecks
fi
printf 'All requested checks passed.\n'
