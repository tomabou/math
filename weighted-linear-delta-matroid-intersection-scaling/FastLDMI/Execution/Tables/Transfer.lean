import FastLDMI.Execution.Tables.Install
import FastLDMI.Execution.Listing.Transfer

/-! # Preserve the parameter witness in the proof for the expanded machine -/

open Matrix Finset LDMI
namespace FastLDMI.CheckedTables
open Global Global.Concrete UniformCost
open Blocking.Tree Blocking.Tree.Tier Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Audit.MatrixLoops
open Audit.Coefficients (fee)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3800
set_option maxHeartbeats 310000

open Operational

theorem transfer {a : IntegerAlgorithm} {C ε : ℝ} (g : UniformCost.Fixed (compiled a) ε C) :
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      (∃! o : LDMI.Result n x y × ExecutionLog a test n x y,
        Evaluates a test J o.1 o.2) ∧
      (∀ s t, Executes a test J s t ↔ ∃ r, Evaluates a test J s r ∧ t = r.cost) ∧
      (∀ s t, Executes a test J s t ↔
        ∃ q, Operates a test J s q ∧ t = operationCount a test q) ∧
      (∀ s r, Evaluates a test J s r →
        Addressed a test r ∧ r.Detailed ∧ (∃ l, Instructions a test r l) ∧
        ∀ l, Instructions a test r l →
          r.cost = (Subcalls.directSteps l).length + Subcalls.sumTimes l ∧
          (∀ u ∈ l, 0 < u.ticks) ∧ l.length ≤ r.cost) ∧
      ∀ s r, Evaluates a test J s r →
        IntegerSpec J s ∧ r.Accounted J ∧
        (r.cost : ℝ) ≤ C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
          Real.log (2 + (maxWeight J : ℝ)) := by
  intro K _ z test n x y J h
  have project := executes_iff_runs a test h
  obtain ⟨⟨⟨s,t⟩,d,_⟩,b⟩ := g K z test n x y J h
  obtain ⟨l,r,_⟩ := (project s t).mp d
  have e : ∃! o : LDMI.Result n x y × RunLog a test n x y, Runs a test J o.1 o.2 := by
    refine ⟨(s,l),r,?_⟩
    rintro ⟨u,v⟩ q
    obtain ⟨i,j⟩ := Operational.single (compiled_fixed a) q r
    exact Prod.ext i j
  refine Listing.recorded a test J
    (C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
      Real.log (2 + (maxWeight J : ℝ))) h ?_
  refine Operational.transfer (compiled_stable a) (compiled_rigid a)
    (ServiceTime.compiled_certified a) (Boundary.compiled_productive a) h e
    (C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ)/2 + ε) *
      Real.log (2 + (maxWeight J : ℝ))) ?_
  intro u v j
  have k : Runs a test J u v := j
  obtain ⟨i,p⟩ := b _ _ ((project u v.cost).mpr ⟨v,k,rfl⟩)
  exact ⟨i,k.safe h,p⟩

end
end FastLDMI.CheckedTables
