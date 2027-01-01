import FastLDMI.Global.Concrete.Addresses
import FastLDMI.Global.Concrete.Settings

/-! # The full theorem with finite parameters, at the two fixed search implementations -/

open LDMI LDMI.Check
namespace FastLDMI
open Global Global.Concrete Blocking.Tree.BandInput

/-- The same finite tables and control constants work on all inputs
over arbitrary fields equipped with a zero test. The output and exact
clock form a unique pair. Existence gives termination. -/
theorem integer_five_halves_concrete (ω : Swift.Reader) (sw : Swift.Available ω)
    (p : TS2.Plant.Code) (v : p.Valid) {ε : ℝ} (h : 0 < ε) :
    ∃ a : Settings ω p v, ∃ A : ℝ, 0 < A ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ℕ, (compiled a).Physical test J o.1 o.2) ∧
        ∀ s t, (compiled a).Physical test J s t →
          IntegerSpec J s ∧ (t:ℝ) ≤ A * (inputSize n x y:ℝ)^(5/2+ε) *
            Real.log (2 + (maxWeight J:ℝ)) :=
  Concrete.optimizes ω sw p v h

end FastLDMI
