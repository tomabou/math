import NR53.NotchTable

/-! Associate every compressed slot with its last original record. Record the event that actually ended this slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {w : Plan} {k p j h H D i : ℕ}

def finalPos (w : Plan) (k : ℕ) := cut (table w) k + len (table w) k

theorem final_next (d : Proper w) (y : Once w) (e : k < (table w).1) :
    cut (table w) (k+1) = finalPos w k + 1 :=
  ((exact_table d y).walk _ e).add.trans (Nat.add_assoc ..).symm

theorem final_strict (d : Proper w) (y : Once w)
    (u : j < k) (v : k < (table w).1) :
    finalPos w j < finalPos w k := by
  obtain ⟨a,_,_⟩ := seen d (fuel w)
  have b := (ordered d u).2
  have m : cut (table w) (j+1) ≤ cut (table w) k := by
    unfold cut table
    rw [read _ (Nat.le_trans u (v.le.trans a)), read _ (v.le.trans a)]
    exact b
  rw [final_next d y (u.trans v)] at m
  exact Nat.lt_of_succ_le (m.trans (Nat.le_add_right _ _))

theorem final_event (d : Proper w) (y : Once w) (v : k < (table w).1) :
    ∃ p < pages w, start w p ≤ finalPos w k ∧
      (finalPos w k + 1 = stop w p ∨ ∃ i ∈ live w,
        Internal w p i ∧ finalPos w k + 1 = enter w p i) := by
  obtain ⟨a,_,c⟩ := seen d (fuel w)
  have q := c k v
  have f : finalPos w k + 1 = boundary w (pos w k) := by
    rw [← final_next d y v,cut,table,read _ (Nat.le_trans v a)]
    exact (forward d k q).2
  have r : start w (pos w k).1 ≤ cut (table w) k := by
    rw [cut,table,read _ (v.le.trans a)]
    exact (valid d k).2.1
  refine ⟨_,q,r.trans (Nat.le_add_right _ _),?_⟩
  rw [f]
  rcases (earliest w (pos w k)).limit.eq_or_lt with t|l
  · exact Or.inl t
  rcases (earliest w (pos w k)).hit with t|⟨i,u,b,t⟩
  · exact (l.ne t).elim
  have z := Bool.and_eq_true_iff.mp b
  exact Or.inr ⟨i,mem_filter.mpr ⟨mem_range.mpr u,z.1⟩,
    ⟨q,(valid d _).2.1.trans_lt (of_decide_eq_true z.2),t ▸ l⟩,t⟩

end NR53.Postorder.Split
