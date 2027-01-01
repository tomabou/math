import FastLDMI.Execution.Stored.Prices

/-! # Every issued word has a finite record at the same position and price -/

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

variable {d : Script n x y K}

theorem issues (u : Active a test n x y) (e : Roster.Executes a test J s q) :
    Ready test n x y q ∧
    ∃ d : Script n x y K, Runs a test J s d ∧ decode test n x y d = q ∧
      d.length = q.length ∧
      d.map (price a test n x y) = q.map (Roster.charge a test n x y) := by
  obtain ⟨h,d,g⟩ := carried u e
  refine ⟨h,d,?_,g,count g,prices g⟩
  unfold Runs
  rw [g]
  exact e

theorem observable (u : Active a test n x y) (k : IsSkew J)
    (s : LDMI.Result n x y) (t : ℕ) :
    FastLDMI.Executes a test J s t ↔
      ∃ d : Script n x y K, Runs a test J s d ∧ t = cost a test n x y d := by
  rw [Roster.equivalent a test k s t]
  constructor
  · rintro ⟨q,g,e⟩
    obtain ⟨_,d,p,h,_⟩ := issues u g
    exact ⟨d,p,e.trans (spent (a:=a) h).symm⟩
  · rintro ⟨d,p,e⟩
    exact ⟨_,p,e.trans (spent (a:=a) (test:=test) (d:=d) rfl)⟩

theorem exact_cost (e : Evaluates a test J s r) (w : Runs a test J t d) :
    t = s ∧ r.cost = cost a test n x y d ∧
    (∀ v ∈ d, 0 < price a test n x y v) ∧ d.length ≤ r.cost := by
  obtain ⟨k,h,_,pos,l⟩ := Roster.information e w
  refine ⟨k,h.trans (spent (a:=a) (test:=test) (d:=d) rfl).symm,?_,?_⟩
  · intro v hv
    exact pos _ (List.mem_map_of_mem hv)
  exact (count (d:=d) (test:=test) rfl).le.trans l

end
end FastLDMI.Saved
