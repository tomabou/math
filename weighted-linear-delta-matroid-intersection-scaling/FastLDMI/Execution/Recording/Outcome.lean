import FastLDMI.Execution.Recording.Bill

/-! # The same result, charges in the same order, and the same total time -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Recording
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 4300
set_option maxHeartbeats 410000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}
variable {d e : Saved.Script n x y K} {w z' : List (Datum K)} {l₁ l₂ : List ℕ}

theorem drives (ev : Saved.Evidence a test J s r) :
    ∃ w : List (Datum K), Records a test J s w := by
  obtain ⟨d,h⟩ := ev.issued
  exact ⟨visible d,d,h,rfl⟩

theorem clocks (ev : Saved.Evidence a test J s r) (t : LDMI.Result n x y) (k : ℕ) :
    FastLDMI.Executes a test J t k ↔
      ∃ w p, Records a test J t w ∧ Bill a test n x y w p ∧ k = p.sum := by
  rw [ev.equivalent]
  constructor
  · rintro ⟨d,h,u⟩
    exact ⟨visible d,_,⟨d,h,rfl⟩,priced a test d,u⟩
  · rintro ⟨w,p,h,u,e⟩
    obtain ⟨d,g,_,c⟩ := realize h u
    exact ⟨d,g,e.trans (congrArg List.sum c)⟩

theorem outcome (ev : Saved.Evidence a test J s r) :
    ∃! o : LDMI.Result n x y × List ℕ,
      ∃ w, Records a test J o.1 w ∧ Bill a test n x y w o.2 := by
  obtain ⟨d,h⟩ := ev.issued
  refine ⟨(s,d.map (Saved.price a test n x y)),⟨visible d,⟨d,h,rfl⟩,priced a test d⟩,?_⟩
  rintro u ⟨w,v,k⟩
  obtain ⟨e,g,_,c⟩ := realize v k
  obtain ⟨f,_,j⟩ := ev.unique _ _ _ _ g h
  exact Prod.ext f (c.trans j)

theorem amount (ev : Saved.Evidence a test J s r)
    (u : Records a test J t w) (v : Bill a test n x y w l₁) :
    t = s ∧ l₁.sum = r.cost ∧ w.length = l₁.length ∧
    (∀ k ∈ l₁, 0 < k) ∧ w.length ≤ r.cost := by
  obtain ⟨d,h,e,j⟩ := realize u v
  obtain ⟨f,g,p,n⟩ := ev.exact _ _ h
  rw [← e,j,visible_length,List.length_map]
  refine ⟨f,g.symm,rfl,?_,n⟩
  intro k b
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp b
  exact p _ i

end
end FastLDMI.Recording
