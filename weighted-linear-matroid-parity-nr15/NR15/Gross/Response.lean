import NR15.Gross.Post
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


namespace Ladder
include v₁ e
theorem toll (p₀ : 0 ≤ δ) (s₁ : Scale N₁ R₁ H₁) (a : A₁ ≤ t)
    (n₀ : n ≤ N₁) (w₀ : w ≤ N₁*factor b N₁) :
    Flag.Panel.fee δ (B₁*H₁) (B₁*H₁+4*m) (n+w) ≤ payroll δ j p t := by
  have b₁ := s₁.workload n₀ w₀ a
  have u := s₁.exponent (b:=b) p₀
  apply le_trans _ (e.post v₁ t)
  apply le_trans _ (le_of_eq (show (((5*B₁^3)*t:ℕ):ℝ) * (((B₁^⌈δ⌉₊:ℕ):ℝ)*(R₁:ℝ)^δ) =
    (extend δ b N₁:ℝ)*(R₁:ℝ)^δ*t by unfold extend;push_cast;ring))
  have z := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr b₁) u (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  unfold Flag.Panel.fee
  convert z using 1
  push_cast
  rfl

theorem raw (p₀ : 0 ≤ δ) (s₁ : Scale N₁ R₁ H₁) (a : A₁ ≤ t) :
    ((N₁*R₁*factor b N₁:ℕ):ℝ) ≤ payroll δ j p t := by
  have h := bar_raw b N₁
  have one := bar_one b N₁
  have x : factor b N₁ ≤ extend δ b N₁ := by
    have y : B₁ ≤ B₁^3 := le_self_pow₀ one (by decide)
    exact (Nat.le_succ _).trans (h.trans (y.trans
      ((Nat.le_mul_of_pos_left _ (show 1 ≤ (5:ℕ) by decide)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos one)))))
  have z := s₁.mass_le.trans a
  apply le_trans _ (e.post v₁ t)
  rw [Nat.cast_mul _ (factor b N₁),mul_comm]
  exact mul_le_mul ((Nat.cast_le.mpr x).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow
      (by exact_mod_cast s₁.rp) p₀))) (Nat.cast_le.mpr z) (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
end Ladder

end NR15.Gross
