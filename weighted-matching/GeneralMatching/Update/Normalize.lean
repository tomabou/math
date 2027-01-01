import GeneralMatching.Update.Push

/-! 補題 5。全体量と各葉への道の不等式、および実行可能性。 -/
namespace GM
open Finset Move
noncomputable section

variable {F : Tree} {G : Network} {c y r b : ℕ → Money} {i j : ℕ}
namespace Shift

theorem gap_pos (h : Shift F G c y b r) (hi : i ∈ F.I) : 0 ≤ gap F y r i := by
  apply F.up_induction (P:=fun i => 0 ≤ gap F y r i) _ _ i hi
  · intro i hr; rw [gap_root y r hr]
  · intro i hi t j hj
    rw [gap_child y r hi hj]
    exact add_nonneg t (sub_nonneg.mpr (h.cap _ (branch_of_kid hi hj)))

theorem push_pos (h : Shift F G c y b r) (hi : i ∈ F.I) : 0 ≤ push F y r i := by
  unfold push
  split
  · exact leftOver_pos ..
  · exact le_min ((h.dec _ hi).trans (h.cap _ (Tree.mem_branch.mpr ⟨hi,‹_›⟩))) (leftOver_pos ..)

theorem push_children (h : Shift F G c y b r) (hi : i ∈ F.branch) :
    (∑ j ∈ F.C i, rest F y r j) + push F y r i ≤ rest F y r i := by
  have ai := F.branch_sub hi
  have dy := h.cap _ hi
  have hy := (h.dec _ ai).trans dy
  have z := leftOver_sum (add_nonneg (h.gap_pos ai) (sub_nonneg.mpr dy))
    (S:=F.C i) (s:=total F r) (fun _ hj => total_pos h.dec (F.kids _ ai hj))
  have eq : leftOver (∑ j ∈ F.C i, total F r j) (gap F y r i+(y i-r i)) =
      leftOver (total F r i) (gap F y r i + y i) := by
    rw [total_down r ai]; unfold leftOver; congr 1; abel
  rw [eq] at z
  rw [sum_congr rfl (fun j hj => show rest F y r j =
    leftOver (total F r j) (gap F y r i + (y i-r i)) by rw [rest,gap_child y r ai hj])]
  rw [push,if_neg (Tree.mem_branch.mp hi).2,add_comm]
  exact (add_le_add le_rfl z).trans_eq (divvy _ _ hy)

theorem push_total (h : Shift F G c y b r) (hi : i ∈ F.I) :
    total F (push F y r) i ≤ rest F y r i := by
  apply F.down_induction (P:=fun i => total F (push F y r) i ≤ rest F y r i) _ i hi
  intro v hv ih
  by_cases hl : v ∈ F.leaves
  · rw [total_leaf _ hl,push,if_pos hl]
  · rw [total_down _ hv,add_comm]
    exact (add_le_add (sum_le_sum ih) le_rfl).trans (h.push_children (Tree.mem_branch.mpr ⟨hv,hl⟩))

theorem push_sum (h : Shift F G c y b r) : (∑ i ∈ F.I, push F y r i) ≤ ∑ i ∈ F.I, r i := by
  rw [F.forest.sum,F.forest.sum r]
  exact sum_le_sum fun i hi => (h.push_total (F.roots hi)).trans_eq (by
    rw [rest,gap_root y r hi,leftOver_eq (total_pos h.dec (F.roots hi)),sub_zero]; rfl)

theorem push_prior (h : Shift F G c y b r) (hi : i ∈ F.I) :
    prior F r i + min (total F r i) (gap F y r i) ≤ prior F (push F y r) i := by
  apply F.up_induction (P:=fun i =>
    prior F r i + min (total F r i) (gap F y r i) ≤ prior F (push F y r) i) _ _ i hi
  · intro a ha
    rw [prior_root _ ha,prior_root _ ha,gap_root y r ha,min_eq_right (total_pos h.dec (F.roots ha)),
      add_zero]
  intro a ha le j hj
  have hb := branch_of_kid ha hj
  have hy := (h.dec _ ha).trans (h.cap _ hb)
  rw [prior_child _ ha hj,prior_child _ ha hj,←prior_eq F r a,←prior_eq F (push F y r) a]
  apply le_trans _ (add_le_add le le_rfl)
  rw [add_assoc,add_assoc,push,if_neg (Tree.mem_branch.mp hb).2,rest,saved _ _ hy,gap_child y r ha hj]
  apply add_le_add le_rfl
  refine le_min ?_ ?_
  · rw [total_down r ha]
    exact add_le_add le_rfl ((min_le_left ..).trans (total_kid h.dec ha hj))
  · apply le_trans (add_le_add le_rfl (min_le_right ..))
    exact le_of_eq (by abel)

theorem push_leaf (h : Shift F G c y b r) (hi : i ∈ F.leaves) :
    F.height r i ≤ F.height (push F y r) i := by
  rw [←prior_eq,←prior_eq F (push F y r)]
  apply le_trans _ (add_le_add (h.push_prior (F.leaves_sub hi)) le_rfl)
  rw [add_assoc,push,if_pos hi,rest,share,total_leaf r hi]

theorem normalized (h : Shift F G c y b r) (eq : F.leaves = G.V) :
    Shift F G c y b (push F y r) := by
  refine ⟨h.inc,fun _ hi => h.push_pos hi,?_,?_⟩
  · intro i hi
    rw [push,if_neg (Tree.mem_branch.mp hi).2]
    exact min_le_left ..
  · intro e he
    obtain ⟨ha,hb⟩ := G.bounds _ (outside_sub F G he)
    rw [←eq] at ha hb
    exact (add_le_add (sub_le_sub_left (h.push_leaf ha) _) (sub_le_sub_left (h.push_leaf hb) _)).trans
      (h.limit _ he)

end Shift
end
end GM
