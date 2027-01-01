import FastLDMI.Execution.Console.Detail
import FastLDMI.Execution.Wires.Transfer

/-! # Instantiating the finite command programs in the uniform existence theorem -/

open LDMI
namespace FastLDMI.Console
open Global Global.Concrete Operational
noncomputable section

set_option maxHeartbeats 410000
set_option maxRecDepth 3900
set_option synthInstance.maxSize 2500

theorem transfer {a : IntegerAlgorithm} {C ε : ℝ} (g : UniformCost.Fixed (Global.Concrete.compiled a) ε C) :
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      (∀ s t, FastLDMI.Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost) ∧
      (∀ s t, FastLDMI.Executes a test J s t ↔
        ∃ q, Operates a test J s q ∧ t = operationCount a test q) ∧
      (∀ s r, Evaluates a test J s r →
        Console.Detailed a test J s r ∧ Wires.Driven a test J s r ∧ Addressed a test r ∧ r.Detailed ∧
        (∃ l, Instructions a test r l) ∧
        ∀ l, Instructions a test r l →
          r.cost = (Subcalls.directSteps l).length + Subcalls.sumTimes l ∧
          (∀ u ∈ l, 0 < u.ticks) ∧ l.length ≤ r.cost) ∧
      ∀ s r, Evaluates a test J s r →
        IntegerSpec J s ∧ r.Accounted J ∧
        (r.cost : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
          Real.log (2 + (maxWeight J : ℝ)) := by
  intro K _ z test n x y J h
  obtain ⟨one,p,q,e,d⟩ := Wires.transfer (a := a) g K z test n x y J h
  exact ⟨one,p,q,fun _ _ u => ⟨detailed h u,e _ _ u⟩,d⟩

end
end FastLDMI.Console
