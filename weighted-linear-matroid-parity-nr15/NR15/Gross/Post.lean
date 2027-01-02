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


theorem bar_min (b N : ℕ) : 4096 ≤ bar b N := by unfold bar;omega
theorem bar_one (b N : ℕ) : 1 ≤ bar b N := by have := bar_min b N;omega
theorem bar_raw (b N : ℕ) : factor b N+1 ≤ bar b N := by unfold bar;omega

include v₁ in
theorem safe_height (x : d ≤ R₁) (y₀ : h ≤ R₁*factor b N₁) :
    2*(d+h) ≤ (B₁*H₁)*(B₁*H₁) := by
  have small : d+h ≤ R₁*(factor b N₁+1) := by rw [mul_add,mul_one,add_comm];gcongr
  apply (Nat.mul_le_mul_left _ small).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v₁.threshold)).trans
  have z := bar_min b N₁
  have w : 2*4194305*(factor b N₁+1) ≤ B₁*B₁ := by
    apply le_trans _ (Nat.mul_le_mul_left _ z)
    unfold bar
    omega
  exact (le_of_eq (by ring : 2*((4194304+1)*H₁^2*(factor b N₁+1)) =
    2*4194305*(factor b N₁+1)*H₁^2)).trans
    ((Nat.mul_le_mul_right _ w).trans (le_of_eq (by ring)))

namespace Scale
include s

theorem workload (u₀ : n ≤ N) (v₀ : w ≤ N*factor b N) (a : a₀ ≤ t) :
    (bar b N*H)*(bar b N*H+4*m)*(n+w) ≤ (5*bar b N^3)*t := by
  have x : n+w ≤ bar b N*N := by
    rw [mul_comm]
    apply le_trans _ (Nat.mul_le_mul_left _ (bar_raw b N))
    rw [mul_add, mul_one,add_comm];gcongr
  have g := bar_one b N
  have b₂ : bar b N*H+4*m ≤ bar b N*(H+4*m) := by
    rw [mul_add];exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ g) _
  have z : H*(H+4*m)*N ≤ 5*t := by
    unfold area at a
    linarith only [a,Nat.mul_le_mul_left N s.hh,Nat.zero_le (N*R),Nat.zero_le (N*H*m)]
  calc
    _ ≤ (bar b N*H)*(bar b N*(H+4*m))*(bar b N*N) := by gcongr
    _ = bar b N^3*(H*(H+4*m)*N) := by ring
    _ ≤ bar b N^3*(5*t) := by gcongr
    _ = _ := by ring

theorem exponent (p₀ : 0 ≤ δ) :
    ((bar b N*H:ℕ):ℝ)^δ ≤ ((bar b N^⌈δ⌉₊:ℕ):ℝ)*(R:ℝ)^δ := by
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Nat.cast_pow]
  have u : (1:ℝ) ≤ bar b N := by exact_mod_cast bar_one b N
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le u (Nat.le_ceil δ) |>.trans_eq
    (Real.rpow_natCast ..)) (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast s.hr) p₀)
      (by positivity) (by positivity)
end Scale

end NR15.Gross
