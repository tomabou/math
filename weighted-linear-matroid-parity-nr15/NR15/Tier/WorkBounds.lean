import NR15.Tier.BundleBound

/-! O3 allowance for the last ordered rank computation. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53
variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
theorem trivial_bound (x : Input F) (n : ℕ) :
    ((n:ℝ)+width x)*width x ≤ work x n := by
  have a : (1:ℝ) ≤ width x := by exact_mod_cast (width_pos x : 1 ≤ _)
  have b : (1:ℝ) ≤ logFactor (limit x) := by exact_mod_cast (logFactor_pos _ : 1 ≤ _)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ b) :
    ((n:ℝ)+width x)*(width x:ℝ)^(3/2:ℝ) ≤ work x n)
  exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le a (by norm_num)) (by positivity)

omit [Field F] [DecidableEq F] in
theorem width_bound (x : Input F) (n : ℕ) : (width x:ℝ) ≤ work x n := by
  have a : (1:ℝ) ≤ width x := by exact_mod_cast (width_pos x : 1 ≤ _)
  exact (le_mul_of_one_le_left (by positivity)
    (a.trans (le_add_of_nonneg_left (Nat.cast_nonneg n)))).trans (trivial_bound x n)

omit [Field F] [DecidableEq F] in
theorem profile_bound (x : Input F) (n c : ℕ) (pos : 0 < n) (nz : 0 < c)
    (len : c ≤ 13*width x) :
    Profile.time (1/8) c n ≤ ((13^3:ℕ):ℝ)*work x n := by
  have p : (1:ℝ) ≤ (min c n:ℕ) := by exact_mod_cast (lt_min nz pos : 1 ≤ min c n)
  have e : ((min c n:ℕ):ℝ) ≤ 13*(width x:ℝ) := by exact_mod_cast (min_le_left _ n).trans len
  have f : ((max c n:ℕ):ℝ) ≤ 13*((n:ℝ)+width x) := by
    exact_mod_cast (show max c n ≤ 13*(n+width x) by omega)
  have b : (1:ℝ) ≤ logFactor (limit x) := by exact_mod_cast (logFactor_pos _ : 1 ≤ _)
  have u : ((min c n:ℕ):ℝ)^((9/4+(1/8))-1:ℝ) ≤ 13^2*(width x:ℝ)^(3/2:ℝ) := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_le p (by norm_num : (9/4+(1/8))-1 ≤ (3/2:ℝ)))
    apply le_trans (Real.rpow_le_rpow (by positivity) e (by norm_num))
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    gcongr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  apply le_trans (mul_le_mul u f (by positivity) (by positivity))
  unfold work
  push_cast
  calc
    _ = 2197*(((n:ℝ)+width x)*(width x:ℝ)^(3/2:ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ b)

end NR15.Tier.Builder
