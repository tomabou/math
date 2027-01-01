/- Adapted from OpenAI math, rev. 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Excerpt or Lean 4.28 compatibility edits. See LICENSES/OAI-ORIGIN. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

open Filter

theorem price_gap {s t : ℝ} (hs : 0 ≤ s) (hlt : s < t) :
    ∃ n r : ℕ, 2 ≤ n ∧ 8 * (n : ℝ) ^ s < r ∧ (r : ℝ) < (n : ℝ) ^ t := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (t - s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop 2).and (ht.eventually_gt_atTop 10)).exists
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h₁ := Real.one_le_rpow hn₁ hs
  refine ⟨n, ⌈9 * (n : ℝ) ^ s⌉₊, hn, (lt_of_lt_of_le (by linarith) (Nat.le_ceil _)), ?_⟩
  calc
    _ < 9 * (n : ℝ) ^ s + 1 := Nat.ceil_lt_add_one (by positivity)
    _ ≤ 10 * (n : ℝ) ^ s := by linarith
    _ < (n : ℝ) ^ (t - s) * (n : ℝ) ^ s := mul_lt_mul_of_pos_right hp (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), sub_add_cancel]

/-- A fixed cost multiplier is absorbed in a single sufficiently high power. -/
theorem absorb_overhead {s : ℝ} {n r D : ℕ} (hn : 2 ≤ n) (hr : 0 < (r : ℝ))
    (hs : (r : ℝ) < (n : ℝ) ^ s) :
    ∃ k : ℕ, 2 ≤ n ^ k ∧ ((r ^ k * D : ℕ) : ℝ) < ((n ^ k : ℕ) : ℝ) ^ s := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hs)
  obtain ⟨k, hk, hbig⟩ :=
    ((eventually_ge_atTop 1).and (ht.eventually_gt_atTop (D : ℝ))).exists
  refine ⟨k, hn.trans ?_, ?_⟩
  · simpa using pow_le_pow_right₀ (show 1 ≤ n by omega) hk
  · rw [div_pow, lt_div_iff₀ (pow_pos hr k)] at hbig
    rw [Nat.cast_mul, Nat.cast_pow r, Nat.cast_pow n, mul_comm]
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm (k : ℝ),
      Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    exact hbig

end OAI.LinearAlgebra.MatrixExponent.Rectangle
