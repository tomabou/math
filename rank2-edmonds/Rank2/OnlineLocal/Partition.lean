import Rank2.OnlineLocal.Index
import Rank2.IndexTree.Leaf

/-! A comparison tree whose leaves are consecutive slots.
The range test for an update needs two index comparisons. Empty
leaves in the final partial block carry no slot. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Rank2.Keys
variable {m n h b : ℕ} {I : Type}

/-- At depth h the subtree starting at b covers [b, b+2^h).
Both child offsets depend only on the current interval. -/
def partition (e : I ≃ Fin n) : ℕ → ℕ → Keys.Tree I
  | 0, b => if p : b < n then .leaf (e.symm ⟨b,p⟩) else .null
  | h+1, b => .fork (partition e h b) (partition e h (b + 2^h))

theorem inside [DecidableEq I] (e : I ≃ Fin n) (h b : ℕ) (i : I) :
    i ∈ (partition e h b).keys ↔ b ≤ (e i).val ∧ (e i).val < b + 2^h := by
  induction h generalizing b with
  | zero =>
    rw [partition]
    split
    · rw [Keys.Tree.keys, Finset.mem_singleton, ← e.injective.eq_iff, e.apply_symm_apply,
        Fin.ext_iff, pow_zero]
      simp only
      omega
    · next p =>
      rw [Keys.Tree.keys]
      constructor
      · intro hi; exact False.elim (Finset.notMem_empty _ hi)
      · intro hi; exact False.elim (p (lt_of_le_of_lt hi.1 (e i).isLt))
  | succ h ih =>
    rw [partition, Keys.Tree.keys, Finset.mem_union, ih, ih, pow_succ]
    omega

theorem height_eq (e : I ≃ Fin n) (h b : ℕ) : (partition e h b).depth = h := by
  induction h generalizing b with
  | zero => rw [partition]; split <;> rfl
  | succ h ih => rw [partition, Keys.Tree.depth, ih, ih, max_self]

theorem proper [DecidableEq I] (e : I ≃ Fin n) (h b : ℕ) : (partition e h b).Proper := by
  induction h generalizing b with
  | zero => rw [partition]; split <;> trivial
  | succ h ih =>
    rw [partition, Keys.Tree.Proper]
    refine ⟨ih _, ih _, Finset.disjoint_left.mpr ?_⟩
    intro i hi hj
    exact (not_lt_of_ge ((inside _ _ _ i).mp hj).1) ((inside _ _ _ i).mp hi).2

def levels (m : ℕ) := Nat.log 2 (2*m) + 1

def tree (m : ℕ) := partition (number m) (levels m) 0

theorem levels_eq (m : ℕ) : levels m = Keys.Tree.limit (Line m) := by
  simp [Keys.Tree.limit, levels, mul_comm]

theorem built (m : ℕ) : (tree m).Proper ∧ (tree m).keys = Finset.univ ∧
    (tree m).depth ≤ Keys.Tree.limit (Line m) := by
  refine ⟨proper _ _ _, ?_, (height_eq _ _ _).le.trans (levels_eq m).le⟩
  ext i
  simp only [tree, inside, Finset.mem_univ, Nat.zero_add, iff_true]
  exact ⟨Nat.zero_le _,(number m i).isLt.trans
    (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) _)⟩

theorem short (m : ℕ) : (tree m).count ≤ 4 * (1 + Fintype.card (Line m)) := by
  have h := (Keys.Tree.count_le (tree m)).trans (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide) (built m).2.2))
  unfold Keys.Tree.limit at h
  rw [pow_succ] at h
  by_cases he : Fintype.card (Line m) = 0
  · simp [he] at h
    omega
  have := Nat.pow_log_le_self 2 he
  omega

end Rank2.OnlineLocal
