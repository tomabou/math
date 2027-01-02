import NR15.Tune.Premium
import NR15.Tune.Rate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tune

open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k h m q n R w s y g u v r : ℕ} {t : Stage F}

namespace Design
variable (v₀ : Design)
local notation "Y₀" => v₀.Y R
local notation "P₀" => v₀.P R
local notation "g₀" => v₀.G R
local notation "C" => v₀.K
local notation "d₀" => v₀.d
local notation "D₀" => v₀.D
local notation "A₀" => v₀.a R w
local notation "H₀" => v₀.H R
local notation "M₀" => v₀.M R w
local notation "R₀" => radius t
local notation "U₀" => v₀.G (radius t)
local notation "V₀" => v₀.N (radius t) (span t)
local notation "F₀" => v₀.f (radius t)
local notation "p₀" => v₀.P (radius t)
local notation "L₀" => logs t
open NR15.Payments NR15.Ages NR15.Tenure
open NR53.Recovery.Mid.Fir.Fast.Rates (coefficient)
local notation "h₀" => v₀.H (radius t)
local notation "B₀" => v₀.B R w

def payrate (δ : ℝ) (t : Stage F) := v₀.base δ (overhead δ) t

private theorem arith {a b e g l r u : ℝ}
    (ca : 0 ≤ a) (cb : 0 ≤ b) (ce : 0 ≤ e) (g1 : 1 ≤ g) (l1 : 1 ≤ l)
    (cr : 0 ≤ r) (cu : 0 ≤ u) (z : b ≤ (128*100+2)*g^10*l) (t : e ≤ g^10*r) :
    (10:ℝ)^20 * a * b^3 * e * (100*g^10*u) * g^30 ≤
    10^48 * a * g^100 * (r*u*l^12) := by
  have cg := zero_le_one.trans g1
  have cl := zero_le_one.trans l1
  calc
    _ ≤ (10:ℝ)^20 * a * ((128*100+2)*g^10*l)^3 * (g^10*r) * (100*g^10*u) * g^30 := by
      have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cb z 3) (show 0 ≤ (10:ℝ)^20*a by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul m t ce (by positivity)) (by positivity)) (by positivity)
    _ = (10:ℝ)^20 * (128*100+2)^3 * 100 * a * g^80 * (r*u*l^3) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) ca)
      (pow_le_pow_right₀ g1 (by decide)) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (by decide)) (by positivity)) (by positivity) (by positivity)

theorem incl (p : 0 < δ) (m : δ ≤ 1) :
    boost δ V₀ h₀ * (V₀:ℝ) * (U₀:ℝ)^30 ≤ v₀.payrate δ t := by
  have c : 0 ≤ coefficient δ := zero_le_one.trans (NR53.Recovery.Mid.Fir.Fast.Rates.one_le p)
  have z : (logFactor (128*V₀):ℝ)+1 ≤ (128*100+2)*(U₀:ℝ)^10*L₀ := by
    exact_mod_cast v₀.digits (t:=t) 128
  have s : 1 ≤ (U₀:ℝ) := Nat.one_le_cast.mpr (v₀.Gpos _)
  have y : 1 ≤ (L₀:ℝ) := Nat.one_le_cast.mpr (logs_pos t)
  have b : 0 ≤ (logFactor (128*V₀):ℝ)+1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
  have u := v₀.raised p m (radius_pos t)
  rw [show (V₀:ℝ)=100*(U₀:ℝ)^10*span t by unfold N;push_cast;rfl]
  exact arith c b (Real.rpow_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (Nat.cast_nonneg h₀)) zero_le_one) _) s y (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Nat.cast_nonneg _) z u

end Design

end NR15.Tune
