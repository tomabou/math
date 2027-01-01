/- Adapted from OpenAI math, rev. 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Excerpt or Lean 4.28 compatibility edits. See LICENSES/OAI-ORIGIN. -/
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Bounds
import Mathlib.Tactic.Positivity

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

theorem side_pow {n i : ℕ} {a : ℝ} (hi : side n a ≤ i) (p : ℕ) :
    side (n ^ p) a ≤ i ^ p := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    mul_comm, Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (Nat.ceil_le.mp hi) _

end OAI.LinearAlgebra.MatrixExponent.Rectangle
