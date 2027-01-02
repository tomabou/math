import NR15.Gross.CashOut

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gross


open NR53
open scoped Classical
variable {N R H m n d W j l h r b k w u v Q B A M Z t y : ℕ}
  {δ : ℝ}
local notation "L" => logFactor N

local notation "f₀" => N * logFactor N
set_option maxHeartbeats 540000
local notation "a₀" => area N R H m
variable (s : Scale N R H)
open NR15.Flag.Aux.Epoch
variable {p : Size}
local notation "N₁" => total p
local notation "R₁" => NR15.Flag.Aux.Epoch.rank p
local notation "H₁" => NR15.Flag.Aux.Epoch.radius p
local notation "U" => NR15.Flag.Aux.Epoch.unit
local notation "C₁" => cash δ N₁ R₁ t
local notation "B₁" => bar b N₁
local notation "A₁" => area N₁ R₁ H₁ m
variable (e : Ladder δ k b j l) (v₁ : Sized 4194304 p)


theorem tripled (p : Size) (δ : ℝ) (j : ℕ) :
    3 * U δ j p ≤ U δ (3*j+2) p := by
  have b : 3*factor j (total p) ≤ factor (3*j+2) (total p) := by
    unfold factor;rw [← mul_assoc]
    exact Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (logFactor_pos _) (by omega))
  unfold NR15.Flag.Aux.Epoch.unit
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity)

namespace Ladder
include e v₁

theorem increase (u₀ : w ≤ 25000*logFactor N₁*A) :
    U δ (3*j+2) p * ((A+w:ℕ):ℝ) ≤ U δ l p * (A:ℝ) := by
  have a : A+w ≤ (1+25000*logFactor N₁)*A := by rw [add_mul,one_mul];omega
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a)
    (show 0 ≤ U δ (3*j+2) p by unfold NR15.Flag.Aux.Epoch.unit; positivity))
  apply le_trans _ (transfer (e.outside p v₁))
  unfold NR15.Flag.Aux.Epoch.unit; push_cast; exact le_of_eq (by ring)

theorem bill {c₀ : ℝ} (u₀ : w ≤ 25000*logFactor N₁*A) (eq : d+y = v+w)
    (charge : c₀ ≤ payroll δ j p (A+d)) :
    payroll δ j p (A+d) + payroll δ j p (A+d) + c₀ + U δ (3*j+2) p * y ≤
      U δ (3*j+2) p * v + U δ l p * A := by
  have z := mul_le_mul_of_nonneg_right (tripled p δ j) (Nat.cast_nonneg (α:=ℝ) (A+d))
  have r := e.increase v₁ u₀
  have e₀ : (d:ℝ)+y = (v:ℝ)+w := by exact_mod_cast eq
  have g := congrArg (fun t : ℝ => U δ (3*j+2) p*t) e₀
  unfold payroll at *
  push_cast at *
  linarith only [charge,g,r,z]
end Ladder

end NR15.Gross
