import FastLDMI.Execution.Recording.Outcome

/-! # Unique accounting on both sides of every instruction boundary -/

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

theorem cut {p q : List (Datum K)} (h : Bill a test n x y (p ++ q) l₁) :
    ∃! u : List ℕ × List ℕ, Bill a test n x y p u.1 ∧ Bill a test n x y q u.2 ∧
      l₁ = u.1 ++ u.2 ∧ l₁.sum = u.1.sum + u.2.sum := by
  have split : ∃ b c, Bill a test n x y p b ∧ Bill a test n x y q c ∧ l₁ = b ++ c := by
    induction p generalizing l₁ with
    | nil => exact ⟨[],l₁,.nil,h,rfl⟩
    | cons x p ih =>
      unfold Bill at h
      cases h with
      | cons v f =>
        obtain ⟨b,c,bp,cq,rfl⟩ := ih f
        exact ⟨_::b,c,.cons v bp,cq,rfl⟩
  obtain ⟨b,c,bp,cq,e⟩ := split
  refine ⟨(b,c),⟨bp,cq,e,?_⟩,?_⟩
  · rw [e,List.sum_append]
  · intro u v
    exact Prod.ext (bill_unique v.1 bp) (bill_unique v.2.1 cq)

theorem join {p q : List (Datum K)}
    (h : Bill a test n x y p l₁) (k : Bill a test n x y q l₂) :
    Bill a test n x y (p ++ q) (l₁ ++ l₂) := by
  unfold Bill at h k
  induction h with
  | nil => exact k
  | cons f _ ih => exact .cons f ih

theorem positive (ev : Saved.Evidence a test J s r)
    (u : Records a test J t w) (v : Bill a test n x y w l₁)
    (p : List ℕ) {k : ℕ} (q : List ℕ) (e : l₁ = p ++ k::q) :
    (p ++ q).sum < r.cost := by
  obtain ⟨_,total,_,pos,_⟩ := amount ev u v
  have live : k ∈ l₁ := by rw [e]; simp
  have hk := pos k live
  rw [← total,e,List.sum_append,List.sum_append,List.sum_cons]
  omega

end
end FastLDMI.Recording
