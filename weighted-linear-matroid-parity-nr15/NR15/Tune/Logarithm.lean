import NR15.Tune.Charge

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

theorem digits (q : ℕ) :
    logFactor (q*V₀)+1 ≤ (q*100+2)*U₀^10*L₀ := by
  have y : q*V₀ ≤ (q*100*U₀^10)*(200*(span t)+Late.major R₀) := by
    unfold N
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have m := logFactor_scale y
  change logFactor _ ≤ (_+1)*L₀ at m
  have p : 1 ≤ U₀^10 := Nat.pow_pos (v₀.Gpos R₀)
  have w : 1 ≤ L₀ := logs_pos t
  rw [add_mul _ 2]
  exact (Nat.add_le_add m w).trans (by
    rw [← add_one_mul]
    exact Nat.mul_le_mul_right _ (by omega))

theorem raised (p : 0 < δ) (small : δ ≤ 1) (r : 0 < R) :
    (6*(H₀:ℝ)+1)^(2*δ) ≤ (g₀:ℝ)^10*(↑(Late.major R):ℝ)^δ := by
  have g : 1 ≤ (g₀:ℝ) := Nat.one_le_cast.mpr (v₀.Gpos _)
  have x : 1 ≤ (H₀:ℝ) := Nat.one_le_cast.mpr (show 0 < H₀ by unfold H; exact Nat.mul_pos (Nat.pow_pos (v₀.Gpos _)) r)
  have l : (6*(H₀:ℝ)+1)^2 ≤ (g₀:ℝ)^10*(↑(Late.major R):ℝ) := by
    calc
      _ ≤ (10*(H₀:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by unfold H Late.major; push_cast; ring
  rw [Real.rpow_mul (by positivity),Real.rpow_two]
  refine (Real.rpow_le_rpow (by positivity) l p.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (one_le_pow₀ g) small)
    (by positivity)

end Design

end NR15.Tune
