import FastLDMI.Execution.Listing.Equivalence
import FastLDMI.Execution.Subcall.Transfer

/-! # Transferring the bound to each complete typed execution -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3900
set_option maxHeartbeats 360000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ} {a : IntegerAlgorithm}
    {test : ZeroOracle z} {r : ExecutionLog a test n x y} {l : List Subcalls.Token}

theorem Listing.recorded (a : IntegerAlgorithm) (test : ZeroOracle z)
    (J : IntegerInput n x y K) (limit : ℝ) (skew : IsSkew J)
    (h : (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      (∀ s t, FastLDMI.Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost) ∧
      ∀ s r, Evaluates a test J s r →
        IntegerSpec J s ∧ r.Accounted J ∧ (r.cost : ℝ) ≤ limit) :
    (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      (∀ s t, FastLDMI.Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost) ∧
      (∀ s t, FastLDMI.Executes a test J s t ↔
        ∃ q, Operates a test J s q ∧ t = operationCount a test q) ∧
      (∀ s r, Evaluates a test J s r →
        Addressed a test r ∧ r.Detailed ∧ (∃ l, Instructions a test r l) ∧
        ∀ l, Instructions a test r l →
          r.cost = (Subcalls.directSteps l).length + Subcalls.sumTimes l ∧
          (∀ u ∈ l, 0 < u.ticks) ∧ l.length ≤ r.cost) ∧
      ∀ s r, Evaluates a test J s r →
        IntegerSpec J s ∧ r.Accounted J ∧ (r.cost : ℝ) ≤ limit := by
  obtain ⟨one,proj,detailed,all⟩ := Subcalls.recorded a test J limit h
  refine ⟨one,proj,executes_iff_operates a test skew,?_,all⟩
  intro s r e
  exact ⟨e.addressed,detailed s r e⟩

end
end FastLDMI
