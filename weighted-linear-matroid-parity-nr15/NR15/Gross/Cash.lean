import NR15.Gross.Heavy
import NR15.Press.Estimate
import NR15.Bar.Limit
import NR15.Tier.ArSpeed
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

def cash (δ : ℝ) (N R t : ℕ) : ℝ := (R:ℝ)^δ * (budget N t:ℝ)

theorem cash_nn : 0 ≤ cash δ N R t := by unfold cash;positivity

namespace Scale
include s
theorem cash_le (p : 0 ≤ δ) (z : w ≤ budget N t) : (w:ℝ) ≤ cash δ N R t := by
  have e : 1 ≤ (R:ℝ)^δ := Real.one_le_rpow (by exact_mod_cast s.rp) p
  exact (Nat.cast_le.mpr z).trans (le_mul_of_one_le_left (by positivity) e)

theorem one_cash (p : 0 ≤ δ) (a : a₀ ≤ t) : 1 ≤ cash δ N R t := by
  simpa using s.cash_le p (paid ((s.ac m).trans a))

theorem prod_cash (p : 0 ≤ δ) (q : h ≤ R) (z : w ≤ budget N t) :
    (h:ℝ)^δ * (w:ℝ) ≤ cash δ N R t := by
  unfold cash;gcongr

theorem reads (p : 0 ≤ δ) (a : a₀ ≤ t) (g : h ≤ 384*H) (q : w ≤ 64*m*H) :
    (Bar.charge f₀ h w:ℝ) ≤ cash δ N R t :=
  s.cash_le p (s.table a g q)

theorem panels (p : 0 ≤ δ) (a : a₀ ≤ t) (g : h ≤ 384*H) (q : w ≤ 56*m+8) :
    Hull.price δ f₀ h w ≤ cash δ N R t := by
  apply le_trans _ (s.prod_cash p ((Nat.mul_le_mul g g).trans s.small) (s.dense a g q))
  unfold Hull.price Spur.price Spur.adjust Spur.amount
  rw [Nat.cast_mul (logFactor _+1)]; exact le_of_eq (mul_left_comm ..)

theorem entry (p : 0 ≤ δ) (a : a₀ ≤ t) (g : h ≤ 64*H) (q : w ≤ 64*H+4*m) :
    Press.bill δ h w f₀ ≤ cash δ N R t := by
  have d : h ≤ 384*H := by omega
  have h₂ : h ≤ R := d.trans ((Nat.le_mul_of_pos_right _ (by have := s.pos; omega)).trans s.small)
  apply le_trans _ (s.prod_cash p h₂ (s.register a g q))
  unfold Press.bill Flag.Panel.fee
  push_cast;exact le_of_eq (by ring)
end Scale

end NR15.Gross
