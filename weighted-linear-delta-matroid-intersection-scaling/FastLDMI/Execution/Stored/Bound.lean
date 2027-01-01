import FastLDMI.Execution.Stored.Evidence

/-! # The answer and the full sequence of charges are uniquely determined -/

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

theorem prices_unique (g : Evidence a test J s r) :
    ∃! o : LDMI.Result n x y × List ℕ,
      ∃ d : Script n x y K, Runs a test J o.1 d ∧ o.2 = d.map (price a test n x y) := by
  obtain ⟨d,h⟩ := g.issued
  refine ⟨⟨s,d.map (price a test n x y)⟩,⟨d,h,rfl⟩,?_⟩
  intro o v
  obtain ⟨w,u,e⟩ := v
  obtain ⟨k,_,b⟩ := g.unique _ _ _ _ u h
  exact Prod.ext k (e.trans b)

theorem bounded {M : ℝ} (g : Evidence a test J s r)
    (p : IntegerSpec J s) (h : (r.cost : ℝ) ≤ M) :
    ∀ t d, Runs a test J t d →
      IntegerSpec J t ∧ (∀ v ∈ d, 0 < price a test n x y v) ∧
      (((d.map (price a test n x y)).sum : ℕ) : ℝ) ≤ M := by
  intro t d u
  obtain ⟨e,k,j,_⟩ := g.exact t d u
  refine ⟨e.symm ▸ p,j,?_⟩
  rw [k] at h
  exact h

end
end FastLDMI.Saved
