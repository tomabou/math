import NR15.Matrix.ProductCode
import NR53.Pad
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Solve the actual block recurrence by a strict geometric gap. The
fixed size of the coefficient tables is absorbed only in the constant. -/
set_option autoImplicit false
namespace NR15.Rect
open NR53
theorem runtime {q R B : ℕ} {s : ℝ}
    (hq : 2 ≤ q) (hs : 0 ≤ s) (hB : (B:ℝ) ≤ (q:ℝ)^s) (hr : (R:ℝ) < (q:ℝ)^s) (H K : ℕ) :
    ∃ C : ℕ, ∀ d : ℕ,
      (Recipe.time R H (fun a => K*B^a) d : ℝ) ≤ C*((q^d:ℕ):ℝ)^s := by
  let z := (q:ℝ)^s
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hz : 1 ≤ z := Real.one_le_rpow q1 (by linarith)
  have gap : 0 < z - R := sub_pos.mpr hr
  obtain ⟨C,hC⟩ := exists_nat_gt (max (H:ℝ) ((H+R*((K:ℝ)+2))/(z-R)))
  have lo : (H:ℝ) ≤ C := (le_max_left _ _).trans hC.le
  have term : H+R*((K:ℝ)+2) ≤ C*(z-R) :=
    (div_le_iff₀ gap).mp ((le_max_right _ _).trans hC.le)
  have aux (d : ℕ) : (Recipe.time R H (fun a => K*B^a) d : ℝ) ≤ C*z^d := by
    induction d with
    | zero => simpa only [Recipe.time,pow_zero,mul_one] using lo
    | succ d ih =>
      have hn : 1 ≤ z^d := one_le_pow₀ hz
      have sm : (B:ℝ)^d ≤ z^d := pow_le_pow_left₀ (by positivity) hB d
      rw [Recipe.time,pow_succ z]
      push_cast
      calc
        _ ≤ H*z^d + R*((K:ℝ)*z^d + C*z^d + 2*z^d) := by
          have h₂ := mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)
          have h₁ := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) H)
          rw [mul_one] at h₂ h₁
          gcongr
        _ = (H+R*((K:ℝ)+2))*z^d + R*C*z^d := by ring
        _ ≤ C*(z-R)*z^d + R*C*z^d := by gcongr
        _ = _ := by ring
  refine ⟨C,fun d => ?_⟩
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),mul_comm (d:ℝ),
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  exact aux d

theorem runtime_clog {q R B : ℕ} {s : ℝ}
    (hq : 2 ≤ q) (hs : 0 ≤ s) (hB : (B:ℝ) ≤ (q:ℝ)^s) (hr : (R:ℝ) < (q:ℝ)^s) (H K : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n →
      (Recipe.time R H (fun a => K*B^a) (Nat.clog q n) : ℝ) ≤ C*(n:ℝ)^s := by
  obtain ⟨D,hD⟩ := runtime hq hs hB hr H K
  obtain ⟨C,hC⟩ := exists_nat_gt ((D:ℝ)*(q:ℝ)^s)
  refine ⟨C,fun n hn => (hD _).trans ?_⟩
  have h₀ : (0:ℝ) ≤ s := by linarith
  have hle : ((q^Nat.clog q n:ℕ):ℝ) ≤ q*(n:ℝ) := by exact_mod_cast pad_side hq hn
  calc
    _ ≤ D * ((q:ℝ)*n)^s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle h₀) (by positivity)
    _ = ((D:ℝ)*(q:ℝ)^s)*(n:ℝ)^s := by
      rw [Real.mul_rpow (by positivity) (by positivity),mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hC.le (by positivity)

end NR15.Rect
