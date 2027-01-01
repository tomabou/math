/- Adapted from OpenAI math, rev. 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Excerpt or Lean 4.28 compatibility edits. See LICENSES/OAI-ORIGIN. -/
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Model
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

theorem side_pos {n : ℕ} (hn : 0 < n) (a : ℝ) : 0 < side n a :=
  Nat.ceil_pos.mpr (by positivity)

theorem side_le {n : ℕ} {a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) :
    (side n a : ℝ) ≤ 2 * (n : ℝ) ^ a := by
  have h : 1 ≤ (n : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hn) ha
  exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)

variable {F : Type*} [Field F] {i j k r : ℕ}

theorem RankLE.cycle (h : RankLE F i j k r) : RankLE F j k i r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => c l x.swap, a, fun l z => b l z.swap, ?_⟩
  intro x y z
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_assoc, mul_comm, mul_left_comm,
    and_assoc, and_comm, and_left_comm, eq_comm] using h y z.swap x.swap

theorem RankLE.transpose (h : RankLE F i j k r) : RankLE F j i k r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => b l x.swap, fun l y => a l y.swap, fun l z => c l z.swap, ?_⟩
  intro x y z
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm, and_assoc, and_comm, and_left_comm,
    eq_comm] using h y.swap x.swap z.swap

/-- Fixing the inner index gives an identity submatrix of the output flattening. -/
theorem RankLE.area (h : RankLE F i j k r) (hk : 0 < k) : i * j ≤ r := by
  obtain ⟨a, b, c, h⟩ := h
  let v : Fin k := ⟨0, hk⟩
  let A : Matrix (Pos i j) (Fin r) F := fun x l => a l (x.1, v) * b l (v, x.2)
  let B : Matrix (Fin r) (Pos i j) F := c
  have hAB : A * B = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [A, B, Prod.ext_iff, true_and] using h (x.1, v) (v, x.2) z
  have := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  simpa only [hAB, Matrix.rank_one, Pos, Fintype.card_prod, Fintype.card_fin] using this

end OAI.LinearAlgebra.MatrixExponent.Rectangle
