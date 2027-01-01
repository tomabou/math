import GeneralMatching.Update.Optimal

/-!
(5) との一致。子のそれ以前に任意の兄弟部分集合を置いた場合を扱う。
したがって入力順のほか、どの固定順を用いてもよい。
-/
namespace GM.Move
open Finset
noncomputable section

def passed (F : Tree) (y r : ℕ → Money) (i : ℕ) := min (total F r i) (gap F y r i)

variable {F : Tree} {G : Network} {c y r b : ℕ → Money} {i j : ℕ}

theorem passed_pos (h : Shift F G c y b r) (hi : i ∈ F.I) : 0 ≤ passed F y r i :=
  le_min (total_pos h.dec hi) (h.gap_pos hi)

theorem passed_plus (F : Tree) (y r : ℕ → Money) (i : ℕ) :
    passed F y r i + rest F y r i = total F r i := share ..

theorem formula_value (F : Tree) (y r : ℕ → Money) (i : ℕ) :
    push F y r i = if i ∈ F.leaves then total F r i - passed F y r i
      else min (y i) (total F r i-passed F y r i) := by
  have t : total F r i - passed F y r i = rest F y r i := by
    rw [←passed_plus,add_sub_cancel_left]
  rw [push,t]

theorem passing (h : Shift F G c y b r)
    (eq : (∑ i ∈ F.I, push F y r i) = ∑ i ∈ F.I, r i)
    (hi : i ∈ F.I) :
    (∑ j ∈ F.C i, passed F y r j) + r i = passed F y r i + push F y r i := by
  have prop : ∀ v ∈ F.I, passed F y r v + total F (push F y r) v = total F r v :=
    fun _ hv => by rw [push_exact h eq hv,passed_plus]
  have p := prop i hi
  rw [total_down _ hi,total_down r hi,←sum_congr (s₁:=F.C i) rfl
    (fun j hj => prop j (F.kids _ hi hj)),sum_add_distrib] at p
  apply (add_right_cancel (b:=∑ j ∈ F.C i, total F (push F y r) j))
  rw [add_comm _ (r i),add_assoc,←p,add_assoc]

theorem min_sum {s : ℕ → Money} {S : Nodes} {a : Money}
    (ha : 0 ≤ a) (hs : ∀ i ∈ S, 0 ≤ s i) :
    min (∑ i ∈ S, s i) a ≤ ∑ i ∈ S, min (s i) a := by
  apply (add_le_add_iff_right (leftOver (∑ i ∈ S, s i) a)).mp
  rw [share]
  apply le_trans _ (add_le_add le_rfl (leftOver_sum ha hs))
  rw [←sum_add_distrib]
  exact le_of_eq (sum_congr rfl (fun _ _ => (share ..).symm))

theorem formula_child (h : Shift F G c y b r)
    (eq : (∑ i ∈ F.I, push F y r i) = ∑ i ∈ F.I, r i)
    (hi : i ∈ F.I) (hj : j ∈ F.C i) (H : Nodes) (sub : H ⊆ (F.C i).erase j) :
    passed F y r j = min (total F r j)
      (max 0 (passed F y r i + y i - r i - ∑ a ∈ H, total F r a)) := by
  let d := passed F y r i + y i - r i
  let a := ∑ k ∈ H, total F r k
  have hi' := branch_of_kid hi hj
  have dpos : 0 ≤ d := sub_nonneg.mpr
    ((h.cap i hi').trans (le_add_of_nonneg_left (passed_pos h hi)))
  have dp (k) (hk : k ∈ F.C i) : d ≤ gap F y r k := by
    rw [gap_child _ _ hi hk]; unfold d; rw [add_sub_assoc]
    exact add_le_add (min_le_right ..) le_rfl
  have small := sub.trans (erase_subset ..)
  have hp : min a d ≤ ∑ k ∈ H, passed F y r k :=
    (min_sum dpos (fun _ hk => total_pos h.dec (F.kids _ hi (small hk)))).trans
      (sum_le_sum fun k hk => min_le_min le_rfl (dp k (small hk)))
  have bound : (∑ k ∈ F.C i, passed F y r k) ≤ d := by
    apply le_sub_iff_add_le.mpr
    rw [passing h eq hi,push,if_neg (Tree.mem_branch.mp hi').2]
    exact add_le_add le_rfl (min_le_left ..)
  have s : insert j H ⊆ F.C i := insert_subset hj small
  have e := sum_le_sum_of_subset_of_nonneg s
    (fun k hk _ => passed_pos h (F.kids _ hi hk))
  rw [sum_insert (fun t => notMem_erase _ _ (sub t))] at e
  have aux := (add_le_add (le_refl (passed F y r j)) hp).trans (e.trans bound)
  change passed F y r j = min (total F r j) (leftOver d a)
  apply le_antisymm
  · refine le_min (min_le_left ..) ((add_le_add_iff_right (min a d)).mp ?_)
    rw [add_comm (leftOver ..),min_comm a d,share,min_comm d a]; exact aux
  · have apos : 0 ≤ a := sum_nonneg fun _ hv => total_pos h.dec (F.kids _ hi (small hv))
    exact min_le_min le_rfl ((max_le dpos (sub_le_self _ apos)).trans (dp _ hj))

end
end GM.Move
