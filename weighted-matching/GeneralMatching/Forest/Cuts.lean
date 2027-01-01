import GeneralMatching.Forest.Network
import GeneralMatching.Forest.Size

/-!
補題 1. マッチングとカットの交差回数。任意の奇集合には少なくとも一回、
単一の葉にはちょうど一回交差する。
-/
namespace GM
open Finset

def Crosses (g : Ends) (S : Nodes) (e : ℕ) :=
  (g.a e ∈ S ∧ g.b e ∉ S) ∨ (g.b e ∈ S ∧ g.a e ∉ S)

instance (g : Ends) (S : Nodes) (e : ℕ) : Decidable (Crosses g S e) := by
  unfold Crosses; infer_instance

def cut (g : Ends) (S : Nodes) (M : List ℕ) := M.toFinset.filter (Crosses g S)
def internal (g : Ends) (S : Nodes) (M : List ℕ) :=
  M.toFinset.filter fun e => g.a e ∈ S ∧ g.b e ∈ S

def mark (S : Nodes) (i : ℕ) := if i ∈ S then 1 else (0:ℕ)

variable {F : Tree} {G : Network} {g : Ends} {S T U : Nodes} {M : List ℕ} {i j v e : ℕ}

@[simp] theorem mem_cut : e ∈ cut g S M ↔ e ∈ M ∧ Crosses g S e := by
  simp [cut]

theorem Pairs.cross_total (h : Pairs g M T) (S : Nodes) :
    (cut g S M).card + 2 * (internal g S M).card = (T ∩ S).card := by
  have rhs : ∑ i ∈ T, mark S i = (T ∩ S).card := by
    simp only [mark,sum_boole,filter_mem_eq_inter,Nat.cast_id]
  have lhs (e) : mark S (g.a e) + mark S (g.b e) =
      (if Crosses g S e then 1 else 0) +
      2 * (if g.a e ∈ S ∧ g.b e ∈ S then 1 else 0) := by
    by_cases ha : g.a e ∈ S <;> by_cases hb : g.b e ∈ S <;> simp [mark,Crosses,ha,hb]
  have eq := h.sum (mark S)
  rw [rhs] at eq
  simp only [lhs,sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at eq
  exact eq

theorem Pairs.cross_odd (h : Pairs g M T) (odd : Odd (T ∩ S).card) : 1 ≤ (cut g S M).card := by
  have := h.cross_total S
  rw [Nat.odd_iff] at odd
  omega

theorem Pairs.cross_one (h : Pairs g M T) (hi : i ∈ T) : (cut g {i} M).card = 1 := by
  have e := h.cross_total {i}
  rw [inter_eq_right.mpr (singleton_subset_iff.mpr hi),card_singleton] at e
  omega

theorem Tree.inter_leaves (F : Tree) (i : ℕ) : F.leaves ∩ F.D i = F.tips i :=
  inter_comm ..

theorem Tree.OddTree.crossing (f : Tree.OddTree F) (eq : F.leaves = G.V) (h : Spans G M)
    (hi : i ∈ F.I) : 1 ≤ (cut G.toEnds (F.D i) M).card := by
  apply h.toPairs.cross_odd
  rw [←eq,F.inter_leaves]; exact f.leaves hi

theorem Tree.cross_leaf (eq : F.leaves = G.V) (h : Spans G M)
    (hi : i ∈ F.leaves) : (cut G.toEnds (F.D i) M).card = 1 := by
  rw [Tree.leaf_set hi]
  exact h.toPairs.cross_one (eq ▸ hi)

end GM
