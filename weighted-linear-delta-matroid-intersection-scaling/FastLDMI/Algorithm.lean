import FastLDMI.Global.Concrete.Main
import FastLDMI.Global.Concrete.Audit
import FastLDMI.TS2.Plant.Supply
import FastLDMI.Blocking.Pipe.Tier.LitePhysical

/-!
# Deterministic integer-weight linear delta-matroid intersection

The size is 1 + the public dimension + the two private dimensions.
The witness is chosen before the field, dimensions and input. It stores
finite coefficient tables and control parameters. The search procedures
and recursive compiler used below are fixed.

An execution includes dimension setup. Its two observations are the returned
answer and the cost of that very execution. In particular the result can be
an infeasibility report, and the clock still has to satisfy the bound.
-/

namespace FastLDMI
open LDMI LDMI.Check
open Global.Concrete Blocking.Tree.BandInput

/-- The admissible finite settings of a single, fixed implementation. -/
abbrev IntegerAlgorithm := Settings Swift.physicalReader TS2.Plant.code TS2.Plant.valid

/-- Finite derivation in the unit-cost arithmetic and comparison model. -/
def Executes (a : IntegerAlgorithm) {K : Type} [Field K] {z : K → Bool}
    (test : ZeroOracle z) {n x y : ℕ} (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (t : ℕ) : Prop :=
  (compiled a).Physical test J s t

/-- The procedure is determined by finite lists and tuples of integer
literals. This description is compile-time data, independent of the input. -/
def listing : IntegerAlgorithm ↪ Global.Concrete.Listing.Text :=
  Global.Concrete.Listing.literal

theorem listing_determines_run {a b : IntegerAlgorithm} (e : listing a = listing b)
    {K : Type} [Field K] {z : K → Bool} (test : ZeroOracle z)
    {n x y : ℕ} (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) :
    Executes a test J s t ↔ Executes b test J s t := by
  rw [listing.injective e]

/-- Existence, termination, determinism, optimality (including infeasibility)
and the pointwise bound. A successful answer contains the public set and
both private witnesses. Zero weights, empty dimensions, negative weights
and characteristic two are included. -/
theorem integer_five_halves (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ℕ, Executes a test J o.1 o.2) ∧
      ∀ s t, Executes a test J s t →
        IntegerSpec J s ∧
        (t : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
          Real.log (2 + (maxWeight J : ℝ)) :=
  integer_five_halves_concrete Swift.physicalReader Swift.physicalReader_ok TS2.Plant.code TS2.Plant.valid hε

end FastLDMI
