import GeneralMatching.Update.Normalize

/-! 同じ乗数が移動後にも使え、各部分木の減少総和が切り詰めた値に一致する。 -/
namespace GM.Move
open Finset Twin
noncomputable section

variable {F : Tree} {G : Network} {c y z b r : ℕ → Money} {l : Clauses}
  {q L : ℕ} {w x : ℕ → ℕ} {d : Twin.Objective} {m : Clause → ℕ} {i j : ℕ}

theorem Bounds.reassign (h : Bounds F G c y L w (inc (assign F b r)) (dec F (assign F b r)) x)
    (shift : Shift F G c y b r) :
    Bounds F G c y L w b r x := by
  rw [assign_eq] at h
  refine ⟨shift,h.lower,h.raise,?_,?_,?_⟩
  · intro i hi t
    exact h.drop _ hi (by rw [dec_value b r hi]; exact t)
  · intro i hi t
    exact h.spare _ hi (by rw [dec_value b r hi]; exact t)
  · intro e he nz
    refine Eq.trans ?_ (h.active e he nz)
    apply sum_congr rfl
    intro j hj
    rw [updated,updated,adjust,adjust,dec_value b r hj]

theorem moved (h : Target F L w d) (row : Rows F G c y l) (eq : F.leaves = G.V)
    (sol : Solves d l m z) (pos : 0 < L) :
    let r := push F y (dec F z)
    Bounds F G c y L w (inc z) r (coeff G (slack F G.toEnds c y) m) ∧
    (∑ i ∈ F.I, r i) = ∑ i ∈ F.I, dec F z i := by
  let r := push F y (dec F z)
  let u := assign F (inc z) r
  have old := (row.ok eq).mp sol.valid
  have valid := old.normalized eq
  have vu : Valid l u := (row.ok eq).mpr (shift_assign eq valid)
  have he : inc z = inc u := (assign_eq ..).symm
  have ht : (∑ i ∈ F.I, dec F u i) = ∑ i ∈ F.I, r i := sum_congr rfl fun _ hi => dec_value _ _ hi
  have balance := h.change he
  rw [ht] at balance
  have le : Twin.score d z ≤ Twin.score d u := by
    apply (add_le_add_iff_right (L • ∑ i ∈ F.I, r i)).mp
    exact (add_le_add le_rfl (nsmul_le_nsmul_right old.push_sum _)).trans_eq balance
  have same := (sol.optimal u vu le).1
  rw [same] at balance
  have mass : (∑ i ∈ F.I, dec F z i) = ∑ i ∈ F.I, r i :=
    nsmul_right_injective pos.ne' (add_left_cancel balance)
  exact ⟨(multipliers h row eq (sol.move vu le)).reassign valid,mass.symm⟩

theorem push_exact (h : Shift F G c y b r)
    (eq : (∑ i ∈ F.I, push F y r i) = ∑ i ∈ F.I, r i)
    (hi : i ∈ F.I) : total F (push F y r) i = rest F y r i := by
  refine F.up_induction (P:=fun i => total F (push F y r) i = rest F y r i) ?_ ?_ i hi
  · intro a ha
    have rt (i) (hi : i ∈ F.R) : total F (push F y r) i ≤ total F r i := by
      have le := h.push_total (F.roots hi)
      rw [rest,gap_root y r hi,leftOver_eq (total_pos h.dec (F.roots hi)),sub_zero] at le
      exact le
    rw [rest,gap_root y r ha,leftOver_eq (total_pos h.dec (F.roots ha)),sub_zero]
    rw [F.forest.sum,F.forest.sum r] at eq
    exact (sum_eq_sum_iff_of_le rt).mp eq a ha
  intro a ha ih j hj
  have le (v) (hv : v ∈ F.C a) := h.push_total (F.kids _ ha hv)
  have rev := h.push_children (branch_of_kid ha hj)
  rw [←ih,total_down _ ha,add_comm] at rev
  exact (sum_eq_sum_iff_of_le le).mp (le_antisymm (sum_le_sum le)
    ((add_le_add_iff_left _).mp rev)) _ hj

theorem moved_zero (h : Shift F G c y b r)
    (hi : i ∈ F.branch) (lt : push F y r i < y i) {j} (hj : j ∈ F.D i) (ne : j ≠ i) :
    push F y r j = 0 := by
  have ai := F.branch_sub hi
  have le : rest F y r i ≤ y i := by
    rw [push,if_neg (Tree.mem_branch.mp hi).2] at lt
    exact le_of_not_gt fun gt => lt.ne (min_eq_left gt.le)
  have z : push F y r i = rest F y r i := by
    rw [push,if_neg (Tree.mem_branch.mp hi).2,min_eq_right le]
  have t := h.push_total ai
  unfold total at t
  rw [←add_sum_erase _ _ (F.self _ ai),←z] at t
  have bound := single_le_sum (s:=(F.D i).erase i) (f:=push F y r)
    (fun _ hv => h.push_pos (F.sub _ ai (mem_erase.mp hv).2)) (mem_erase.mpr ⟨ne,hj⟩)
  exact le_antisymm (bound.trans ((add_le_add_iff_left _).mp (t.trans_eq (add_zero _).symm))) (h.push_pos (F.sub _ ai hj))

end
end GM.Move
