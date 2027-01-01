import FastLDMI.Invocation.Common
import FastLDMI.Main

/-! # Uniformity of the operational theorem under completion of partial calls -/

open LDMI
namespace FastLDMI
open Global Global.Concrete Operational Invocation UniformCost
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 380000

/-- The same finite literal list and the very same real coefficient
work for every completion. The operational statement is the one for
the installed procedure. No equality of solution labels across different
interpretations is assumed here. -/
theorem robust_intersection (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧ Audit.LiveTables.Installed a.val ∧
    (∀ f : Resolver, ∃! b : Invocation.Algorithm f,
      Invocation.text b = listing a ∧ Fixed (Invocation.program f b) ε C) ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      (∀ s t, Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost) ∧
      (∀ s t, Executes a test J s t ↔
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
        Gate.Guaranteed a test J s r C ε ∧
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
  obtain ⟨s,t⟩ := CheckedTables.scheme hε
  obtain ⟨v,k⟩ := specialize s Blocking.Tree.BandInput.Swift.physicalReader
    Blocking.Tree.BandInput.Swift.physicalReader_ok TS2.Plant.code TS2.Plant.valid
  let a : IntegerAlgorithm := ⟨s.params,v⟩
  have g : UniformCost.Fixed (compiled a) ε s.bound := k
  exact ⟨a,s.bound,s.bound_pos,Audit.LiveTables.installed (CheckedTables.installed s t),
    Invocation.instances s,Gate.transfer g⟩

end
end FastLDMI
