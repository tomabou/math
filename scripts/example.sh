#!/usr/bin/env bash
# Evaluate a one-element instance of the solver after lake build.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
usage() {
  printf 'Usage: bash scripts/example.sh {full|conflict|empty}\n' >&2
  exit 2
}
[[ $# -eq 1 ]] || usage
case "$1" in
  full)     left=true;  right=true ;;
  conflict) left=true;  right=false ;;
  empty)    left=false; right=false ;;
  *) usage ;;
esac

work="$(mktemp -d LDMIExampleXXXXXXXX)"
trap 'rm -f "$work/Single.lean"; rmdir "$work"' EXIT
cat > "$work/Single.lean" <<'LEAN'
import LDMI
namespace ExampleRun
open LDMI

def emptyInput : Instance 0 0 0 ℚ ℚ :=
  ⟨fun _ _ => 0, ∅, fun _ _ => 0, ∅, fun _ => 0⟩

def inspect (A : Algorithm) {n x y : ℕ} (I : Instance n x y ℚ ℚ) :=
  let z := fun a : ℚ => decide (a = 0)
  let p := (A ℚ ℚ z (fun _ => decide_eq_true_iff) n x y).2
  let r := p.run I
  (r.value, r.time, inputWords ℚ ℚ n x y + r.peak)


def single (p q : Bool) (w : ℚ) : Instance 1 0 0 ℚ ℚ :=
  ⟨fun _ _ => 0, if p then Finset.univ else ∅,
   fun _ _ => 0, if q then Finset.univ else ∅, fun _ => w⟩

end ExampleRun
open ExampleRun LDMI
LEAN
printf '#eval inspect solver (single %s %s 1)\n' "$left" "$right" >> "$work/Single.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true "$work/Single.lean"
