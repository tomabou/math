import FastLDMI.Global.Finder.Total
import FastLDMI.Pulse.Core

/-! # The local heavy-star circuit and its published data -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {a l : ℤ} {n b γ L : ℕ} {v : Axis V}

/-- There is one named heavy child h.  The boundary cost b counts all other
slots, plus the hub of the heavy child.  Heights grow toward better labels. -/
def side (s : Slots V) (h : V) := (univ.filter fun i => s.hub i ≠ h).card + 1

/-- The caller supplies the heavy hub, the physical blank k, the child
prices q and the price a of the distinguished functional f. -/
structure Problem (s : Slots V) (B : Matrix V V K) (f : V → K)
    (h : V) (q : V → ℤ) (a : ℤ) : Prop extends s.Total B f where
  ordered : s.Ordered
  heavy : s.hub h = h
  evenHeavy : (univ.filter fun i => s.hub i = h).card % 2 = 0
  matrix : ∀ i j, B i j ≠ 0 → q i + q j = 0
  row : ∀ i, f i ≠ 0 → q i = a

/-- Before taking the positive edge, each nonblank output has one price.
The omitted row k is the new blank. -/
structure Exact (k : V) (s : Slots V) (B : Matrix V V K) (f : V → K)
    (q : V → ℤ) (a : ℤ) (u : Record V K) (r : V → ℤ) : Prop
    extends u.Correct k s B f where
  covers_all : u.indices = univ.erase k
  distinct : Set.InjOn u.height ↑u.indices
  pivot : r k = a
  pure : ∀ i, i ≠ k → ∀ j, u.vector i j ≠ 0 → q j = r i

/-- Each interval adds a multiple of one source to ordinary outputs.
It is restricted to these outputs.  Both endpoints are included, and
the dyadic label L = 1 includes the exceptional end intervals. -/
structure Band (V K : Type) where
  priority : Bool
  lo : ℤ
  hi : ℤ
  bucket : ℕ
  key : ℕ
  coeff : V → K

def Band.hit (w : Band V K) (s : Slots V) (q : V → ℤ) (i : V) :=
  let z := if w.priority then (s.height i:ℤ) else q i
  w.lo ≤ z ∧ z ≤ w.hi

/-- A use of the core on one external vector returns
the new values on J and the correction sources computed from the
old values on J.  It does not read any of the other inputs. -/
abbrev Signal (V K : Type) := (V → K) × (ℕ → K)

structure Machine (V K : Type) where
  price : V → ℤ
  height : V → ℕ
  special : List V
  bands : List (Band V K)
  lookup : V → Pulse (Finset V)
  up : (V → K) → Pulse (Signal V K)

abbrev Solver (V K : Type) := Axis V → V → Slots V → Matrix V V K → (V → K) →
  V → (V → ℤ) → ℤ → Pulse (Machine V K)

end Heavy

end
end FastLDMI.Global.Finder
