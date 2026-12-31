import Rank2.Scale.Bank
/-! Including one full-size numerical solve and the initial imbalance
of the history accounts. -/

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


theorem gap {i : ℕ} (hi : i ≤ 7) : R^i*R^9 ≤ Z*M*U :=
  mul_le_mul (hs.narrow hi) (nine m k) (by positivity) (by have := hs.nonneg;positivity)

theorem factorUp (i j : ℕ) (hij : i ≤ j) : Z^i*M*U ≤ Z^j*M*U :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs.zpow i j hij)
    (by positivity)) (posU m k)

theorem outer (j : ℕ) : M*U ≤ Z^j*M*U :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (hs.one_mul j)) (posU ..)

theorem basic (j : ℕ) : U ≤ Z^j*M*U :=
  (le_mul_of_one_le_left (posU m k) (one m)).trans (hs.outer j)

theorem full (i j : ℕ) (hi : i ≤ 16) : Z^j*R^i ≤ Z^(j+1)*M*U := by
  have he : R^i ≤ Z*M*U := (hs.rpow i 16 hi).trans (by
    simpa only [show (16:ℕ) = 7+9 by decide,pow_add] using hs.gap (show 7 ≤ 7 by decide))
  have hz := hs.nonneg
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ Z^j by positivity)).trans_eq
    (by rw [pow_succ];ring)

theorem times_k (i j : ℕ) (hi : i ≤ 9) : M*R^i ≤ Z^j*M*U :=
  (mul_le_mul_of_nonneg_left (hs.small hi) (show 0 ≤ M by positivity)).trans (hs.outer j)

theorem mm (j : ℕ) : M*M ≤ Z^j*M*U :=
  (mul_le_mul_of_nonneg_left (size m k) (show 0 ≤ M by positivity)).trans (hs.outer j)

theorem oneM (j : ℕ) : Z^j*M ≤ Z^j*M*U := by
  have hz := hs.nonneg
  exact le_mul_of_one_le_right (by positivity) (first ..)

end Scale
end Rank2.Local.Improve

