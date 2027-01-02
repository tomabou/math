import NR15.Gross.Ladder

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


def payroll (δ : ℝ) (j : ℕ) (p : Size) (t : ℕ) := U δ j p * (t:ℝ)

theorem transfer {w : ℕ} (h : w ≤ factor j N₁) :
    (w:ℝ)*(R₁:ℝ)^δ*t ≤ payroll δ j p t := by
  unfold payroll NR15.Flag.Aux.Epoch.unit
  gcongr

namespace Ladder
include e v₁

theorem pre (t : ℕ) :
    10 * cash δ N₁ R₁ t + U δ k p * (t:ℝ) ≤ payroll δ j p t := by
  have h : 10*budget N₁ 1 + factor k N₁ ≤ factor j N₁ :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right ..).trans (e.inside p v₁))
  apply le_trans _ (transfer h)
  unfold cash budget NR15.Flag.Aux.Epoch.unit
  push_cast;exact le_of_eq (by ring)

theorem charge (g : w ≤ budget N₁ t) : U δ b p * (w:ℝ) ≤ payroll δ j p t := by
  have h : factor b N₁*budget N₁ 1 ≤ factor j N₁ :=
    (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (e.inside p v₁))
  apply le_trans _ (transfer h)
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr g)
    (show 0 ≤ U δ b p by unfold NR15.Flag.Aux.Epoch.unit; positivity))
  unfold budget NR15.Flag.Aux.Epoch.unit
  push_cast;exact le_of_eq (by ring)

theorem post (t : ℕ) :
    (extend δ b N₁:ℝ)*(R₁:ℝ)^δ*t ≤ payroll δ j p t :=
  transfer ((Nat.le_add_left ..).trans (e.inside p v₁))

end Ladder

end NR15.Gross
