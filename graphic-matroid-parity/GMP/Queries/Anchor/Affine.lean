import GMP.Queries.Anchor.Prices

/-!
# Linearity in the per-arrival reserve

The branching factor is not subsumed into a polylogarithm.
-/

namespace GMP.Queries.Anchor

open GMP.Structures

variable {a b w c u l r : ℕ}

theorem scaled (pos : 0 < a) (n : ℕ) : n ≤ a*n := by
  exact Nat.le_mul_of_pos_left n pos

theorem plus (pos : 0 < a) (le : b ≤ a*w) (n : ℕ) : b+n ≤ a*(w+n) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add le (scaled pos n)

theorem scale_factor (pos : 0 < a) (d : ℕ) {b w : ℕ} (le : b ≤ a*w) :
    Marks.factor d b ≤ a*Marks.factor d w := by
  induction d generalizing b w with
  | zero => simp [Marks.factor]
  | succ d ih =>
    rw [Marks.factor,Marks.factor,Nat.mul_add a (_+2+4)]
    refine Nat.add_le_add (plus pos (plus pos le 2) 4) (ih ?_)
    exact plus pos ((Nat.add_le_add le le).trans_eq (Nat.mul_add a _ _).symm) 7

theorem scale_marks (pos : 0 < a) (d r : ℕ) (le : b ≤ a*w) :
    Marks.cost d r b ≤ a*Marks.cost d r w := by
  apply plus pos
  rw [Nat.mul_add,Nat.mul_add a (9*d),Nat.mul_left_comm a (Marks.overhead d)]
  exact Nat.add_le_add (scaled pos _) (Nat.add_le_add (scaled pos _)
    (Nat.mul_le_mul_left _ (scale_factor pos d le)))

theorem scale_debit (pos : 0 < a) (d r : ℕ) (h : b ≤ a*c) (f : u ≤ a*l) :
    Bridge.debit d r b u ≤ a*Bridge.debit d r c l := by
  apply plus pos
  rw [Nat.mul_add,Nat.mul_add a (Marks.cost _ _ _)]
  exact Nat.add_le_add (Nat.add_le_add (scale_marks pos d r (plus pos h 2)) h) f

end GMP.Queries.Anchor
