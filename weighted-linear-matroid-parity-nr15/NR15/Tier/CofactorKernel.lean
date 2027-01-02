import NR15.Tier.Deletion

/-!
The signed cofactor pair is exactly an ordinary kernel response,
with both components padded to preserve the common coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset Active
variable {F R I : Type} [Field F] [Fintype R] [Fintype I] [DecidableEq I]

omit [Fintype I] [Fintype R] [DecidableEq I] in
theorem witness {x : Space F R I} (n : x ≠ 0) :
    (∃ u, x.1 u ≠ 0) ∨ ∃ i b, x.2 (i,b) ≠ 0 := by
  by_contra! h
  exact n (Prod.ext (LinearMap.ext h.1) (funext (fun ⟨i,b⟩ => h.2 i b)))

omit [Fintype I] in
theorem column_ne (A : I × Bool → R → F) (s : Label I) (i : I) (b : Bool) :
    column A s (i,b) ≠ 0 ↔ i ∈ s ∧ row A (s.erase i) (A (i,!b)) ≠ 0 := by
  by_cases e : i ∈ s <;> cases b <;> simp [column,e]

theorem vector_response (A : I × Bool → R → F) (s : Label I) :
    Response F (Null A s) (vector A s) := by
  constructor
  · intro n
    have k := vector_null A s
    rcases witness n with ⟨u,h⟩|⟨i,b,h⟩
    · exact ((row_frame A s u).mp h).row_test k h
    · have r := ((column_ne A s i b).mp h).2
      exact ((row_frame _ _ _).mp r).col_test k h
  · intro x h
    rcases witness h.ne with ⟨u,n⟩|⟨i,b,n⟩
    · have t := (row_frame A s u).mpr (row_test_frame h n)
      exact fun e => t (congrArg (fun v : Space F R I => v.1 u) e)
    · have m : i ∈ s := by_contra (fun e => n (h.kill.sparse _ e b))
      have t := (column_ne A s i b).mpr ⟨m,(row_frame _ _ _).mpr (col_test_frame h n)⟩
      exact fun e => t (congrArg (fun v : Space F R I => v.2 (i,b)) e)

end NR15.Tier.Exterior
