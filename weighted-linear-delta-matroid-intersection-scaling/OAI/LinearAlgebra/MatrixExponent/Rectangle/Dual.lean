/- Adapted from OpenAI math, rev. 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Excerpt or Lean 4.28 compatibility edits. See LICENSES/OAI-ORIGIN. -/
import OAI.LinearAlgebra.MatrixExponent.Rectangle.Model
import Mathlib.Tactic.Linarith

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {a b c : ℝ}

theorem U_plane (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a = 0 ∨ b = 0 ∨ c = 0) : U a b c = a + b + c := by
  unfold U
  split_ifs with h₁ h₂
  · have : c = 0 := by
      rw [le_min_iff] at h₁
      rcases h with h | h | h <;> linarith [h₁.1, h₁.2]
    simp [this, benchmark]
  · rw [min_eq_left h₂] at h₁
    have : a = 0 := by rcases h with h | h | h <;> linarith
    simp [this, benchmark]
  · rw [min_eq_right (le_of_not_ge h₂)] at h₁
    have : b = 0 := by rcases h with h | h | h <;> linarith
    simp [this, benchmark, add_comm]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
