import Rank2.Forest.Quarter

/-! Consequences of the primitive tariff assumptions, expressed
entirely in natural-number arithmetic. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


theorem root_hi (hn : 0 < n) : (root n:ℝ) ≤ 2*(n:ℝ)^((1:ℝ)/4) :=
  Stripe.side_hi hn (by norm_num)

theorem fifth (hn : 0 < n) :
    (n:ℝ)*root n ≤ 2*(n:ℝ)^((5:ℝ)/4) := by
  rw [show (5:ℝ)/4 = 1+1/4 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,
    mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (root_hi hn) (by positivity)

theorem three (hn : 0 < n) :
    (n:ℝ)*root n*root n ≤ 4*(n:ℝ)^((3:ℝ)/2) := by
  have hs := mul_le_mul (fifth hn) (root_hi hn) (Nat.cast_nonneg _) (by positivity)
  apply hs.trans_eq
  rw [show (3:ℝ)/2 = 5/4+1/4 by norm_num,Real.rpow_add (show (0:ℝ) < n by positivity)]
  ring

theorem starter (m : ℕ) :
    width m*(width m*root (width m)) ≤ 2*Tariffs.start m := by
  have hm := width_pos m
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Stripe.side_lo (width m) (9/4)) (by norm_num : (0:ℝ) ≤ 2))
  rw [show (9:ℝ)/4 = 1+5/4 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,
    mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (fifth hm) (by positivity)

variable (j : Design m n p)

theorem letter : j.gap ≤ j.block :=
  j.terms.band.trans j.terms.narrow

theorem outer : j.block ≤ width m := j.terms.bound

theorem block : width j.block ≤ 2*j.block := by
  have := j.pos
  unfold width
  omega

theorem cap : width j.limit ≤ 8*width m := by
  have := j.cap
  unfold width
  omega

theorem base : width m ≤ j.rate := by
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ j.terms.move
  simpa using (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ width m by exact_mod_cast width_pos m)
    (by norm_num : (1:ℝ) ≤ 5/4))

theorem positive : 0 < j.rate := (width_pos m).trans_le (base j)

theorem fifth_rate : width m*root (width m) ≤ 2*j.rate := by
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  exact (fifth (width_pos m)).trans (mul_le_mul_of_nonneg_left j.terms.move (by norm_num))

theorem third_rate : width j.limit*root (width j.limit)*root (width j.limit) ≤ 4*j.rate := by
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  exact (three (width_pos j.limit)).trans
    (mul_le_mul_of_nonneg_left j.terms.inner (by norm_num))

theorem medium_scan (hs : j.single = false) :
    width m*j.block*root (width j.limit) ≤ 2*(j.gap*j.rate) := by
  have ht := j.terms.extra hs
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (root_hi (width_pos j.limit)) (by positivity)

theorem medium_decision (hs : j.single = false) :
    width m*(width j.limit*root (width j.limit)) ≤ 4*(j.gap*j.rate) := by
  have ht := j.terms.decision hs
  have ha := Nat.le_mul_of_pos_right (width j.limit*root (width j.limit))
    (root_pos (width_pos j.limit))
  refine le_trans (Nat.mul_le_mul_left _ ha) ?_
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (three (width_pos j.limit)) (by positivity)

theorem start_rate : Tariffs.start m ≤ width m*j.rate := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,show (9:ℝ)/4 = 1+5/4 by norm_num,
    Real.rpow_add (show (0:ℝ) < width m by exact_mod_cast width_pos _),Real.rpow_one]
  exact mul_le_mul_of_nonneg_left j.terms.move (by positivity)

end Rank2.Forest.Epoch.Finance

