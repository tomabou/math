import NR53.RatioTariff

/-! A comparison of natural powers is equivalent to comparing the two cost estimates. The program uses no real arithmetic. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.WideChoice
open Finset Elim Oblong
variable {F : Type} [Field F] [DecidableEq F] {s δ : ℝ} {I : Type*}
  {n m k t w r : ℕ} {T : I → ℝ}

def plain (n t : ℕ) := n*t^12 ≤ (span n t)^12
instance (n t : ℕ) : Decidable (plain n t) := by unfold plain;infer_instance

theorem power_iff (n t : ℕ) : plain n t ↔ (n:ℝ)^((1:ℝ)/12)*t ≤ span n t := by
  have z : ((n:ℝ)^((1:ℝ)/12)*t)^12 = (n:ℝ)*t^12 := by
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (12:ℕ) ≠ 0),z]
  unfold plain
  norm_cast

theorem prefer (p : 0 < n) (e : 9/4 < s) :
    plain n t ↔ wideTime s n t ≤ price (slope s) n t := by
  have u : (0:ℝ) < n := by positivity
  rw [power_iff,price,slope,ite_eq_left e,wideTime,wideTime,
    show s-1 = (s-1/12-1)+1/12 by ring,Real.rpow_add u,mul_assoc]
  exact (mul_le_mul_iff_right₀ (by positivity)).symm

theorem shorter (p : 0 < n) (a : plain n t) : tariff s n t = wideTime s n t := by
  by_cases e : 9/4 < s
  · exact min_eq_left ((prefer p e).mp a)
  · exact plain_only e _ _

theorem longer (p : 0 < n) (e : 9/4 < s) (a : ¬ plain n t) :
    tariff s n t = price (slope s) n t :=
  min_eq_right (le_of_not_ge (mt (prefer p e).mpr a))

theorem plain_diag (n : ℕ) : plain n n := by
  have h := (Nat.lt_succ_sqrt n).le
  have c : n ≤ (n.sqrt+1)^12 := by
    rw [← pow_two] at h
    exact h.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  unfold plain
  calc
    _ ≤ (n.sqrt+1)^12*n^12 := Nat.mul_le_mul_right _ c
    _ = (n*(n.sqrt+1))^12 := by rw [mul_pow,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_add_left ..) _

/-! Square operations fit in the selected budget. The recursion contracts at the slower of the two geometric ratios. -/
theorem diag (p : 0 < n) : tariff s n n = (n:ℝ)^s := by
  rw [shorter p (plain_diag n),wideTime,← Real.rpow_add_one (by positivity),sub_add_cancel]

theorem power (p : 0 < n) (v : n ≤ t) (h : 2 ≤ s) : (n:ℝ)^s ≤ tariff s n t :=
  (diag p).symm.trans_le (increase h le_rfl v)

theorem regular (p : 0 < n) (v : n ≤ t) (h : 2 ≤ s) :
    wideTime s n n ≤ tariff s n t :=
  (shorter p (plain_diag n)).symm.trans_le (increase h le_rfl v)

theorem step (s : ℝ) (n t : ℕ) :
    (2:ℝ)^(slope s-1)*tariff s n t ≤ tariff s (n+n) t := by
  have q (a : ℝ) (w : ℕ) : (2:ℝ)^(a-1)*wideTime a n w = wideTime a (n+n) w := by
    unfold wideTime
    rw [Nat.cast_add,← two_mul,Real.mul_rpow (by norm_num) (by positivity),mul_assoc]
  apply le_min
  · exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (sub_le_sub_right (slope_le s) 1)) (use_plain s n t)
        (nonneg ..) (by positivity)).trans_eq (q s t)
  · refine (mul_le_mul_of_nonneg_left (use_long s n t)
      (by positivity : 0 ≤ (2:ℝ)^(slope s-1))).trans ?_
    rw [price,q]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (span_mono (Nat.le_add_right ..) le_rfl)) (by positivity)

theorem halve (s : ℝ) (n t : ℕ) :
    tariff s n t + tariff s n t ≤ (2:ℝ)/2^(slope s-1)*tariff s (n+n) t := by
  rw [← two_mul,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    mul_assoc,mul_comm (tariff s n t)]
  exact mul_le_mul_of_nonneg_left (step s n t) (by norm_num)

/-! A common cost comparison for rectangular padding, including a nonunit multiplier on both dimensions. -/
theorem span_scale (p : 0 < k) (a : n ≤ k*m) (b : t ≤ k*w) :
    span n t ≤ k^2*span m w := by
  have l : k ≤ k^2 := Nat.le_self_pow (by decide) _
  have h : n.sqrt+1 ≤ k*(m.sqrt+1) := by
    by_contra! f
    have c : (k*(m.sqrt+1))^2 ≤ n :=
      (Nat.pow_le_pow_left (show k*(m.sqrt+1) ≤ n.sqrt by omega) _).trans
        (Ordinary.Route.SquareRoot.square n)
    rw [mul_pow] at c
    have d : k*m < k^2*(m.sqrt+1)^2 := (Nat.mul_le_mul_right m l).trans_lt
      (Nat.mul_lt_mul_of_pos_left (by rw [pow_two];exact Nat.lt_succ_sqrt _) (by positivity))
    omega
  unfold span
  rw [Nat.mul_add (k^2) w]
  exact Nat.add_le_add (b.trans (Nat.mul_le_mul_right _ l))
    ((Nat.mul_le_mul a h).trans_eq (by ring))

theorem grow_width (p : 0 < k) (a : n ≤ k*m) (b : t ≤ k^2*w) (h : 2 ≤ s) :
    wideTime s n t ≤ ((k:ℝ)^(s+1))*wideTime s m w := by
  have u : (0:ℝ) < k := by positivity
  refine (wide_mono a h).trans ?_
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b)
    (by positivity : 0 ≤ ((k*m:ℕ):ℝ)^(s-1))).trans_eq ?_
  unfold wideTime
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Real.mul_rpow u.le (by positivity),
    show s+1=s-1+2 by ring,Real.rpow_add u,Real.rpow_two]
  ring

theorem grow (p : 0 < k) (a : n ≤ k*m) (b : t ≤ k*w) (h : 2 ≤ s) :
    tariff s n t ≤ (k:ℝ)^(s+1)*tariff s m w := by
  unfold tariff
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (k:ℝ)^(s+1))]
  apply min_le_min
  · exact grow_width p a (b.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))) h
  · refine (grow_width p a (span_scale p a b) (slope_ge h)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr p)
        (add_le_add_left (slope_le s) 1)) (by unfold wideTime;positivity)

end NR53.WideChoice
