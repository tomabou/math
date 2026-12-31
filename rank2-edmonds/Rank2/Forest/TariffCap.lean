import Rank2.Forest.TariffForm

/-! The cap is inversely proportional to the current gap, including
rounding. For extra panels the lower endpoint of the band suffices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Tariffs
open Stripe MM

variable {m n a b d w u H r i j k A L : ℕ} {α β x e ε η C D U c z : ℝ} {s : Bool}


theorem cap_product (ha : a ≤ width m) : a*width (cap m a) ≤ 10*width m := by
  have hl := Nat.div_mul_le_self (8*m) a
  unfold width cap
  rw [mul_add,mul_add,mul_comm a (8*m/a)]
  unfold width at ha
  omega

theorem cap_power (ha : a ≤ width m) (hl : (width m:ℝ)^α ≤ a) :
    (width (cap m a):ℝ) ≤ 10*(width m:ℝ)^(1-α) := by
  have hm := positive m
  have hp : (a:ℝ)*width (cap m a) ≤ 10*width m := by exact_mod_cast cap_product ha
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hm α)
  rw [mul_left_comm _ (10:ℝ),← Real.rpow_add hm,add_sub_cancel,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans hp

theorem cap_quarter (ha : a ≤ width m) (hl : (width m:ℝ)^α ≤ a)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (width (cap m a):ℝ)^z ≤ 10*(width m:ℝ)^((1-α)*z) := by
  have hm := positive m
  have he := Real.rpow_le_rpow (Nat.cast_nonneg _) (cap_power ha hl) hz
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hm.le] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10) hz') (by positivity))

theorem cap_three (ha : a ≤ width m) (hl : (width m:ℝ)^α ≤ a) :
    (width (cap m a):ℝ)^((3:ℝ)/2) ≤ 100*(width m:ℝ)^((1-α)*(3/2)) := by
  have hm := positive m
  have he := Real.rpow_le_rpow (Nat.cast_nonneg _) (cap_power ha hl)
    (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hm.le] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10)
    (by norm_num : (3:ℝ)/2 ≤ 2) using 1
  norm_num

theorem cap_cost (ha : a ≤ width m) (hp : 0 < a) :
    (a:ℝ)*(width (cap m a):ℝ)^((3:ℝ)/2) ≤ 100*(width m:ℝ)^((3:ℝ)/2) := by
  have hm := positive m
  have hc := positive (cap m a)
  have hl := cap_quarter ha (by rw [Real.rpow_zero];exact_mod_cast hp :
    (width m:ℝ)^(0:ℝ) ≤ a) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht : (a:ℝ)*width (cap m a) ≤ 10*width m := by exact_mod_cast cap_product ha
  rw [sub_zero,one_mul] at hl
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add hc,Real.rpow_one,
    Real.rpow_add hm,Real.rpow_one,← mul_assoc]
  exact (mul_le_mul ht hl (by positivity) (by positivity)).trans_eq (by ring)

theorem Due.inner (p : Due m a r e η C) (he : 0 < η) (hh : 5/2 ≤ e)
    (ha : a ≤ width m) (hp : 0 < a) :
    (width (cap m a):ℝ)^((3:ℝ)/2) ≤ r :=
  le_of_mul_le_mul_left ((cap_cost ha hp).trans (p.pay p.ample (by linarith)))
    (by exact_mod_cast hp : (0:ℝ) < a)

theorem Due.move (p : Due m a r e η C) (he : 0 < η) (h : Band s α β x e)
    (ha : a ≤ side (width m) x) (hp : 0 < a) :
    (width m:ℝ)^((5:ℝ)/4) ≤ r := by
  have hm := positive m
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < a by exact_mod_cast hp)
  refine ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr ha).trans (side_hi (pos m) h.nonneg))
    (Real.rpow_nonneg hm.le ((5:ℝ)/4)))).trans ?_
  rw [mul_assoc,← Real.rpow_add hm]
  exact p.pay (by linarith [p.ample]) (by linarith [h.shift])

end Rank2.Forest.Tariffs

