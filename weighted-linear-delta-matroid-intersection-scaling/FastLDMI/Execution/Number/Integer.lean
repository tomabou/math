import FastLDMI.Execution.Number.Physical
import FastLDMI.Algorithm

/-! Replace the public integer algorithm's setup by the operational interpreter. -/

namespace FastLDMI.Steps
open LDMI LDMI.Check

variable {K : Type} [Field K] {z : K → Bool} {n x y t : ℕ}

def numberExecutes (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) : Prop :=
  numberPhysical (Global.Concrete.compiled a) test J s t

theorem executes_number_iff (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (s : LDMI.Result n x y) (t : ℕ) :
    Executes a test J s t ↔ numberExecutes a test J s t :=
  physical_number_iff (Global.Concrete.compiled a) test J s t

theorem number_five_halves (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ℕ, numberExecutes a test J o.1 o.2) ∧
      ∀ s t, numberExecutes a test J s t →
        IntegerSpec J s ∧
        (t : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
          Real.log (2 + (maxWeight J : ℝ)) := by
  simp only [← executes_number_iff]
  exact integer_five_halves ε hε

end FastLDMI.Steps
