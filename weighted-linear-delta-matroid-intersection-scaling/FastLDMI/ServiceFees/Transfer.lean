import FastLDMI.ServiceSteps.Transfer
import FastLDMI.ServiceFees.Certified

/-! # One theorem including accounting for every operation -/

open LDMI
namespace FastLDMI.ServiceSteps
open Global.Concrete Operational
noncomputable section

set_option synthInstance.maxSize 2700
set_option maxRecDepth 3900
set_option maxHeartbeats 460000

theorem complete_transfer {a : IntegerAlgorithm} {C ε : ℝ} (g : UniformCost.Fixed (Global.Concrete.compiled a) ε C) :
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
        Audit.Mass.fixed J r (Audit.Mass.allowance C ε (n+x+y+1) (maxWeight J)) ∧
        Movement.Bounded a test J s r C ε ∧
        ServiceSteps.Certified a test J s r C ε ∧
        Recording.Detailed a test J s r ∧ Saved.Evidence a test J s r ∧ Roster.Ledger a test J s r ∧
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
  obtain ⟨one,p,q,e,j,u,v⟩ := ServiceSteps.transfer (a:=a) g K z test n x y J h
  refine ⟨one,p,q,e,j,?_,v⟩
  intro s r w
  obtain ⟨mass,motion,paid,running⟩ := u s r w
  exact ⟨mass,motion,certify paid,running⟩

end
end FastLDMI.ServiceSteps
