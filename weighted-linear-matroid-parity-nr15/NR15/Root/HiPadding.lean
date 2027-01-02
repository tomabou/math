import NR15.Root.HiRate
import NR15.Root.HiIncrease

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR15.Flag.Aux
variable (t : Stage F)
local notation "n₀" => total (size t)
local notation "r₀" => rank (size t)
local notation "h₁" => radius (size t)

local notation "L" => logFactor (total (size t))
variable {k l : ℕ}

open NR15.Descent

theorem square_log {M : ℕ} (a : M ≤ n₀*n₀) : logFactor M ≤ 4*L := by
  have e : M+2 ≤ (n₀+2)^2 := by nlinarith only [a,Nat.zero_le n₀]
  have y : n₀+2 < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have f := e.trans_lt (Nat.pow_lt_pow_left y (by decide : 2 ≠ 0))
  rw [← pow_mul] at f
  have s : logFactor M < (L+1)*2 := Nat.log_lt_of_lt_pow (by omega) f
  have := logFactor_pos n₀
  omega

theorem penalty_bound : penalty (10*wide t*t.rows) ≤ 256*L*(n₀*r₀) := by
  have i : 10*wide t*t.rows ≤ n₀*r₀ := by
    rw [mul_comm 10,mul_assoc]
    exact Nat.mul_le_mul (wide_total _) (le_trans (by unfold high;omega) (high_rank _))
  have e : logFactor (10*wide t*t.rows) ≤ 2*L+1 := by
    have a := i.trans (Nat.mul_le_mul_left _ (sized t).rows)
    have u : 10*wide t*t.rows+2 ≤ (n₀+2)^2 := by nlinarith only [a,Nat.zero_le n₀]
    have y : n₀+2 < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
    have f := u.trans_lt (Nat.pow_lt_pow_left y (by decide : 2 ≠ 0))
    rw [← pow_mul] at f
    have s : logFactor (10*wide t*t.rows) < (L+1)*2 := Nat.log_lt_of_lt_pow (by omega) f
    omega
  have p : 4 ≤ L := by
    have s : 16 ≤ n₀ := (show 16 ≤ wide t by unfold wide;omega).trans (wide_total _)
    exact (show 4 ≤ logFactor 16 by decide).trans (logFactor_mono s)
  have b := dyadic_le (10*wide t*t.rows)
  have := logFactor_pos n₀
  exact Nat.mul_le_mul (by omega : 16*(dyadic (10*wide t*t.rows)+dyadic (10*wide t*t.rows)+1) ≤ 256*L) i

theorem high_price (k l C : ℕ) (s : k ≤ l) (a : C*(k+1) ≤ l+1) :
    (C:ℝ) * Epoch.rate δ k (size t) ≤ Epoch.rate δ l (size t) := by
  have w : C * Epoch.factor k n₀ ≤ Epoch.factor l n₀ := by
    rw [Epoch.factor,←mul_assoc]
    exact expense a s
  rw [shape_cost t,shape_cost t,mul_left_comm,←Nat.cast_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ w))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem credit_inc (k : ℕ) :
    Epoch.unit δ k (size t)*(penalty (10*wide t*t.rows):ℝ) ≤
      (256:ℝ)*Epoch.rate δ (k+1) (size t) := by
  have i : Epoch.factor k n₀ * penalty (10*wide t*t.rows) ≤
      256*(r₀*n₀*Epoch.factor (k+1) n₀) := by
    have u : Epoch.factor k n₀ * L ≤ Epoch.factor (k+1) n₀ := by
      rw [Epoch.factor,Epoch.factor,mul_assoc,←pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    refine (Nat.mul_le_mul_left _ (penalty_bound t)).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u))
    exact le_of_eq (by ring)
  rw [Epoch.unit,shape_cost t,mul_comm _ ((r₀:ℝ)^δ),mul_assoc,mul_left_comm 256]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast i) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Glide
end NR15.Root.High
