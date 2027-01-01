import FastLDMI.Execution.Stored.Active
import FastLDMI.Execution.Stored.Bound
import FastLDMI.Execution.Roster.Transfer

/-! # The general execution theorem with finite records -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}

theorem transfer {a : IntegerAlgorithm} {C ε : ℝ} (g : UniformCost.Fixed (Global.Concrete.compiled a) ε C) :
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      (∀ s t, FastLDMI.Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost) ∧
      (∀ s t, FastLDMI.Executes a test J s t ↔
        ∃ q, Operates a test J s q ∧ t = operationCount a test q) ∧
      (∃! o : LDMI.Result n x y × List ℕ,
        ∃ d : Saved.Script n x y K, Saved.Runs a test J o.1 d ∧
          o.2 = d.map (Saved.price a test n x y)) ∧
      (∀ s d, Saved.Runs a test J s d →
        IntegerSpec J s ∧ (∀ v ∈ d, 0 < Saved.price a test n x y v) ∧
        (((d.map (Saved.price a test n x y)).sum : ℕ) : ℝ) ≤
          C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
            Real.log (2 + (maxWeight J : ℝ))) ∧
      (∀ s r, Evaluates a test J s r →
        Evidence a test J s r ∧ Roster.Ledger a test J s r ∧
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
  obtain ⟨one,p,q,e,d⟩ := Roster.transfer (a := a) g K z test n x y J h
  obtain ⟨out,u⟩ := one.exists
  have ev := evidence h u
  obtain ⟨ok,_,ub⟩ := d _ _ u
  exact ⟨one,p,q,prices_unique ev,bounded ev ok ub,
    fun _ _ w => ⟨evidence h w,e _ _ w⟩,d⟩

end
end FastLDMI.Saved
