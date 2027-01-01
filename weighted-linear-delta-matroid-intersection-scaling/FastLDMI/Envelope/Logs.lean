import FastLDMI.Envelope.Fees

namespace FastLDMI.Envelope
open Scaling Numeric Numeric.Dispatch Reduction Reduction.Physical
noncomputable section

variable {n d x y m u α M f b e q N W r k : ℕ} {ε δ A : ℝ}

/-! # Binary length estimates

Only the length of the signed weight parameter remains logarithmic in
the final estimate. The dimension logarithms are absorbed into an
arbitrarily small positive exponent.
-/

def ratio := (2:ℝ) / Real.log 2

theorem log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem ratio_pos : 0 < ratio := div_pos (by norm_num) log_two

theorem logBits (p : 0 < d) :
    (d.log2:ℝ) * Real.log 2 ≤ Real.log (d:ℝ) := by
  have h : (2:ℝ)^d.log2 ≤ d := by exact_mod_cast Nat.log2_self_le p.ne'
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) h

theorem weight (W : ℕ) :
    (bits (W+1) : ℝ) ≤ ratio * Real.log (2+(W:ℝ)) := by
  have p : (0:ℝ) < ((W+1:ℕ):ℝ) := by positivity
  have a := (logBits (Nat.succ_pos W)).trans
    (Real.log_le_log p (show ((W+1:ℕ):ℝ) ≤ 2+(W:ℝ) by push_cast;linarith))
  have b := Real.log_le_log (show (0:ℝ) < 2 by norm_num) (le_add_of_nonneg_right
    (show (0:ℝ) ≤ W by positivity))
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ log_two]
  unfold bits
  rw [Nat.cast_add,Nat.cast_one]
  linarith

def logCost (ε : ℝ) := 1 / ε / Real.log 2 + 1

theorem logCost_pos (a : 0 < ε) : 0 < logCost ε :=
  add_pos (div_pos (div_pos one_pos a) log_two) one_pos

theorem length (p : 0 < d) (a : 0 < ε) :
    (bits d:ℝ) ≤ logCost ε * (d:ℝ)^ε := by
  have h := (logBits p).trans (Real.log_le_rpow_div (Nat.cast_nonneg _) a)
  have i := (le_div_iff₀ log_two).mpr h
  have j := Real.one_le_rpow (show (1:ℝ) ≤ d by exact_mod_cast p) a.le
  unfold bits logCost
  push_cast
  exact (add_le_add i j).trans (le_of_eq (by ring))

theorem power (p : 0 < d) (a : 0 < ε) (j : 0 < r) :
    (bits d:ℝ)^r ≤ logCost (ε / r)^r * (d:ℝ)^ε := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (bits d)) (length p
    (show 0 < ε / (r:ℝ) by positivity)) r
  rwa [mul_pow,← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity)] at h

theorem root (z : M^2 ≤ 4*d) : (M:ℝ) ≤ 2*(d:ℝ)^(1/2:ℝ) := by
  have h : (M:ℝ)^2 ≤ (4:ℝ)*d := by exact_mod_cast z
  have g := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity),Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by simpa only [show (2:ℝ)^2 = 4 by norm_num] using Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_eq_rpow] at g
  exact g

end
end FastLDMI.Envelope
