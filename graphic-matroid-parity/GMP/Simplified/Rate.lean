import GMP.Reduction.Array
import GMP.Solver.Main

/-!
# Running time in both the original and the retained dimensions

The unscreened program first simplifies the raw list. This avoids
a logarithmic factor on occurrences that will be discarded. The
minimum below occurs only in the statement of the time guarantee.
Neither the retained dimensions nor the price are extra inputs.
-/

namespace GMP.Simplified

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

/-- Pay linearly for all original labels and vertices. The product
term uses only retained pairs and their incident vertices. -/
noncomputable def price : ℝ :=
  1 + (n : ℝ) + m + (G.retained.card : ℝ) * Real.sqrt G.active.card *
    Real.log (2 * (G.active.card : ℝ))

noncomputable def rate : ℝ := min (allowance n m) (price G)

theorem linear_le : 1 + (n : ℝ) + m ≤ price G := by
  unfold price
  apply le_add_of_nonneg_right
  by_cases zero : G.active.card = 0
  · simp [zero]
  have h : 1 ≤ 2 * (G.active.card : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * G.active.card by omega)
  exact mul_nonneg (by positivity) (Real.log_nonneg h)

theorem reduced_le : Time.target G.active.card G.retained.card ≤ price G := by
  unfold Time.target price
  have bound : (G.active.card : ℝ) ≤ n := Nat.cast_le.mpr G.active_le
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem one_le : 1 ≤ rate G := by
  apply le_min
  · by_cases hz : n = 0
    · simp [allowance,hz]
    have pos := Nat.pos_of_ne_zero hz
    rw [allowance_pos pos]
    exact le_trans (by exact_mod_cast pos) (Time.target_ge_vertices pos _)
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m])
    (linear_le G)

end GMP.Simplified
