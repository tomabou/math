import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical scales in the running-time analysis

The real powers in this file occur only in the mathematical bound.
The program can test each rational power threshold by comparing integer powers.
The constants in the estimates do not depend on the instance.
-/

namespace GMP.Time

noncomputable section

/-- Number of bits used as the logarithmic parameter, including the ceiling. -/
def width (n : ℕ) : ℕ := Nat.clog 2 (2 * n)

/-- Real coercion of the logarithmic parameter. -/
def W (n : ℕ) : ℝ := width n

/-- A fixed power of the number of active vertices. -/
def scale (n : ℕ) (a : ℝ) : ℝ := (n : ℝ) ^ a

variable {n m : ℕ} {a b : ℝ}

theorem width_pos (hn : 0 < n) : 0 < width n :=
  lt_of_lt_of_le (Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ 2*n)) (Nat.log_le_clog _ _)

theorem width_mono (h : n ≤ m) : width n ≤ width m :=
  Nat.clog_monotone 2 (Nat.mul_le_mul_left 2 h)

theorem W_mono (h : n ≤ m) : W n ≤ W m := Nat.cast_le.mpr (width_mono h)

theorem W_nonneg (n : ℕ) : 0 ≤ W n := Nat.cast_nonneg _

theorem W_one (hn : 0 < n) : 1 ≤ W n := by
  unfold W
  exact_mod_cast (show 1 ≤ width n from width_pos hn)

theorem W_pos (hn : 0 < n) : 0 < W n := zero_lt_one.trans_le (W_one hn)

theorem scale_nonneg (n : ℕ) (a : ℝ) : 0 ≤ scale n a := Real.rpow_nonneg (by positivity) _

theorem scale_pos (hn : 0 < n) (a : ℝ) : 0 < scale n a := Real.rpow_pos_of_pos (by positivity) _

theorem scale_mono (hn : 0 < n) (h : a ≤ b) : scale n a ≤ scale n b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n from hn)) h

theorem scale_ge_one (hn : 0 < n) (h : 0 ≤ a) : 1 ≤ scale n a :=
  Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n from hn)) h

@[simp] theorem scale_one (n : ℕ) : scale n 1 = n := Real.rpow_one _

@[simp] theorem scale_zero (n : ℕ) : scale n 0 = 1 := Real.rpow_zero _

theorem scale_sqrt (n : ℕ) : scale n (1/2) = Real.sqrt n := (Real.sqrt_eq_rpow _).symm

theorem scale_mul (hn : 0 < n) (a b : ℝ) :
    scale n a * scale n b = scale n (a+b) :=
  (Real.rpow_add (by positivity) a b).symm

theorem scale_div (hn : 0 < n) (a b : ℝ) :
    scale n a / scale n b = scale n (a-b) :=
  (Real.rpow_sub (by positivity) a b).symm

theorem scale_rpow (n : ℕ) (a b : ℝ) :
    scale n a ^ b = scale n (a*b) :=
  (Real.rpow_mul (by positivity) a b).symm

theorem scale_pow (n : ℕ) (a : ℝ) (k : ℕ) :
    scale n a ^ k = scale n (a*k) :=
  (Real.rpow_mul_natCast (by positivity) a k).symm

theorem scale_le_self (hn : 0 < n) (h : a ≤ 1) : scale n a ≤ n :=
  (scale_mono hn h).trans_eq (scale_one n)

theorem width_ceil (n : ℕ) :
    width n = ⌈Real.logb 2 (2 * n)⌉₊ := by
  simpa [width] using (Real.natCeil_logb_natCast 2 (2*n)).symm

theorem W_le_log (hn : 0 < n) :
    W n ≤ (2 / Real.log 2) * Real.log (2 * (n : ℝ)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (2 : ℝ) ≤ 2*n := by exact_mod_cast (show 2 ≤ 2*n by omega)
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h
  have hle : 1 ≤ Real.log (2 * (n : ℝ)) / Real.log 2 :=
    (le_div_iff₀ h2).mpr (by simpa using hl)
  unfold W
  rw [width_ceil]
  have hc := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    ((by norm_num : (1:ℝ) ≤ 2).trans h))
  rw [Real.logb] at hc
  calc
    _ ≤ Real.log (2 * (n : ℝ)) / Real.log 2 + 1 := hc.le
    _ ≤ 2 * (Real.log (2 * (n : ℝ)) / Real.log 2) := by linarith
    _ = _ := by ring

theorem log_le_W (hn : 0 < n) : Real.log n ≤ W n := by
  have h : (n : ℝ) ≤ 2 ^ width n := by
    exact_mod_cast (Nat.le_trans (by omega : n ≤ 2*n) (Nat.le_pow_clog (by decide : 1 < 2) _))
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h1
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact h1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)

/-- A uniform (including small instances) polylogarithm absorption bound. -/
theorem absorb (c : ℕ) (ha : 0 < a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n → W n ^ c ≤ D * scale n a := by
  let δ : ℝ := a / (c+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := (2 / Real.log 2) * (2 ^ δ / δ)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K ^ c, pow_nonneg hK _, ?_⟩
  intro n hn
  have hW : W n ≤ K * scale n δ := by
    calc
      _ ≤ (2 / Real.log 2) * Real.log (2 * (n : ℝ)) := W_le_log hn
      _ ≤ (2 / Real.log 2) * ((2 * (n : ℝ)) ^ δ / δ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hd) (by positivity)
      _ = K * scale n δ := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        unfold K scale
        ring
  calc
    _ ≤ (K * scale n δ) ^ c := pow_le_pow_left₀ (W_nonneg _) hW _
    _ = K ^ c * scale n (δ*c) := by rw [mul_pow, scale_pow]
    _ ≤ K ^ c * scale n a := by
      refine mul_le_mul_of_nonneg_left (scale_mono hn ?_) (pow_nonneg hK _)
      calc
        _ ≤ δ * (c+1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
        _ = a := div_mul_cancel₀ _ (by positivity : (c:ℝ)+1 ≠ 0)

end

end GMP.Time
