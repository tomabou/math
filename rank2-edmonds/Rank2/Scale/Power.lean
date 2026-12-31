import Rank2.Scale.Basic
/-! The two exponents needed for the cost of an enlargement to 64k⁴. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open History
variable {m n p k w E j d q : ℕ} {c : Pack} {a : Gear d m k} {δ ε Z : ℝ}

namespace Scale
local notation "M" => (width m : ℝ)
local notation "R" => (k : ℝ)
local notation "U" => burden m k

variable (hs : Scale c δ m k w Z)
include hs


theorem amount_le (u : ℝ) (hu : 0 ≤ u) :
    (width (slots k):ℝ)^(u+δ) ≤
      (65:ℝ)^u * R^((4:ℝ)*u) * Z := by
  have hx : 0 < (width (slots k):ℝ) := by have := one (slots k);linarith
  have ht := Real.rpow_le_rpow (by positivity) hs.slotWidth hu
  rw [Real.mul_rpow (by norm_num) (by positivity),
      ←Real.rpow_natCast_mul (by positivity),Nat.cast_ofNat] at ht
  rw [Real.rpow_add hx]
  exact mul_le_mul ht hs.slack (by positivity) (by positivity)

theorem fee :
    (width (slots k):ℝ)^(9/4+δ) ≤ 65^3 * R^9 * Z := by
  have hh := hs.amount_le (9/4) (by norm_num)
  rw [show (4:ℝ)*(9/4) = ((9:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
  have hv : (65:ℝ)^((9:ℝ)/4) ≤ 65^3 := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv
    (by positivity)) hs.nonneg)

theorem unitPrice :
    (width (slots k):ℝ)^(3/2+δ) ≤ 65^2 * R^6 * Z := by
  have hh := hs.amount_le (3/2) (by norm_num)
  rw [show (4:ℝ)*(3/2) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hh
  have hv : (65:ℝ)^((3:ℝ)/2) ≤ 65^2 := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv
    (by positivity)) hs.nonneg)

theorem unitCost :
    costUnit c.update δ k ≤ 4225 * Z^2 * R^6 := by
  exact (mul_le_mul hs.update_le hs.unitPrice (by positivity) hs.nonneg).trans_eq (by ring)

theorem fixedCost :
    c.update*(width (slots k):ℝ)^(9/4+δ) ≤ 274625 * Z^2 * R^9 := by
  exact (mul_le_mul hs.update_le hs.fee (by positivity) hs.nonneg).trans_eq (by ring)

end Scale
end Rank2.Local.Improve

