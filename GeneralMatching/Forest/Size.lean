import GeneralMatching.Forest.Ancestors
import Mathlib.Algebra.Ring.Parity

/-! 奇数性、全節点数、および部分木ごとの印の上限の合計。 -/
namespace GM.Tree
open Finset
noncomputable section
variable {F : Tree} {i j k : ℕ}

structure OddTree (F : Tree) : Prop where
  odd : ∀ i ∈ F.branch, Odd (F.C i).card
  large : ∀ i ∈ F.branch, 3 ≤ (F.C i).card

theorem sum_mod_two {S : Nodes} {a : ℕ → ℕ} (h : ∀ i ∈ S, Odd (a i)) :
    (∑ i ∈ S, a i) % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi]
    have ha := Nat.odd_iff.mp (h i (mem_insert_self ..))
    have hb := ih (fun j hj => h j (mem_insert_of_mem hj))
    omega

theorem OddTree.leaves (h : OddTree F) (hi : i ∈ F.I) : Odd (F.tips i).card := by
  refine F.down_induction (P:=fun v => Odd (F.tips v).card) ?_ _ hi
  intro j hj ih
  by_cases leaf : j ∈ F.leaves
  · rw [leaf_tips leaf,card_singleton]
    exact Nat.odd_iff.mpr rfl
  have hb := mem_branch.mpr ⟨hj,leaf⟩
  rw [(child_tips hb).card,Nat.odd_iff,sum_mod_two ih]
  exact Nat.odd_iff.mp (h.odd _ hb)

theorem sum_down {V : Type} [AddCommMonoid V] (a : ℕ → V) (hi : i ∈ F.I) :
    (∑ j ∈ F.D i, a j) = a i + ∑ j ∈ F.C i, ∑ k ∈ F.D j, a k := by
  rw [← (F.split _ hi).sum,add_comm,sum_erase_add _ _ (F.self _ hi)]

theorem card_down (hi : i ∈ F.I) :
    (F.D i).card = 1 + ∑ j ∈ F.C i, (F.D j).card := by
  simpa using sum_down (fun _ => (1:ℕ)) hi

theorem OddTree.subtree (h : OddTree F) (hi : i ∈ F.I) :
    (F.D i).card + 1 ≤ 2*(F.tips i).card := by
  refine F.down_induction (P:=fun j => (F.D j).card + 1 ≤ 2*(F.tips j).card) ?_ _ hi
  intro j hj ih
  by_cases leaf : j ∈ F.leaves
  · rw [leaf_set leaf,leaf_tips leaf,card_singleton]
  have hb := mem_branch.mpr ⟨hj,leaf⟩
  have le := sum_le_sum ih
  rw [sum_add_distrib,←mul_sum] at le
  rw [card_down hj,(child_tips hb).card]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at le
  have := h.large _ hb
  omega

theorem OddTree.total (h : OddTree F) : F.I.card + F.R.card ≤ 2*F.leaves.card := by
  have le := sum_le_sum (s:=F.R) fun i hi => h.subtree (F.roots hi)
  rw [sum_add_distrib,←F.forest.card,←mul_sum,←F.root_tips.card] at le
  simpa using le

theorem child_total (F : Tree) : (∑ i ∈ F.I, (F.C i).card) + F.R.card = F.I.card := by
  rw [←F.parents.card,card_sdiff_add_card_eq_card F.roots]

theorem mass (F : Tree) (a : ℕ → ℕ)
    (h : ∀ i ∈ F.R, a i + 1 ≤ 2*(F.tips i).card) :
    (∑ i ∈ F.R, a i) + F.R.card ≤ 2*F.leaves.card := by
  have le := sum_le_sum h
  rw [sum_add_distrib,←mul_sum,←F.root_tips.card] at le
  simpa using le

end
end GM.Tree
