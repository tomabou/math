import FastLDMI.Execution.Subcall.PaidTrace
import FastLDMI.Execution.Full.Erasure

/-! # Recovering service and method instructions for the same run -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700
set_option maxHeartbeats 340000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}

theorem Subcalls.recorded (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (limit : ℝ)
    (h : (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      (∀ s t, Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost) ∧
      ∀ s r, Evaluates a test J s r →
        IntegerSpec J s ∧ r.Accounted J ∧ (r.cost : ℝ) ≤ limit) :
    (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      (∀ s t, Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost) ∧
      (∀ s r, Evaluates a test J s r →
        r.Detailed ∧ (∃ l, Instructions a test r l) ∧
        ∀ l, Instructions a test r l →
          r.cost = (Subcalls.directSteps l).length + Subcalls.sumTimes l ∧
          (∀ u ∈ l, 0 < u.ticks) ∧ l.length ≤ r.cost) ∧
      ∀ s r, Evaluates a test J s r →
        IntegerSpec J s ∧ r.Accounted J ∧ (r.cost : ℝ) ≤ limit := by
  obtain ⟨one,proj,all⟩ := h
  refine ⟨one,proj,?_,all⟩
  intro s r e
  have d : r.Detailed := Operational.subcall_detail (Subcalls.tables a)
    (all _ _ e).2.1.expansion
  exact ⟨d,instructions_exist a test d,fun _ k => k.each_step⟩

end
end FastLDMI
