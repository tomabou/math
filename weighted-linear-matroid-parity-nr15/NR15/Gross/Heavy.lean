import NR15.Gross.Square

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

namespace Scale
include s
theorem amount (p : a₀ ≤ t) (h : d ≤ 5000*L*a₀) (q : w ≤ t) :
    16*(w+d) ≤ 100000*L*t := by
  have l := Nat.le_mul_of_pos_left t (logFactor_pos N)
  linarith only [l,q,h,Nat.mul_le_mul_left L p,Nat.zero_le t]

theorem shifted (v₀ : v ≤ N) (w₀ : w ≤ R) (y₀ : y ≤ 100000*L*t)
    (p : a₀ ≤ t) (z : b ≤ 2097152*L) :
    N*R + N*H*m + (21*v*w+1120*v*H*m+y)*b^2 ≤ budget N t := by
  have e : 21*v*w+1120*v*H*m+y ≤ 102000*L*t := by
    have e₁ := Nat.mul_le_mul v₀ w₀
    have e₂ := Nat.mul_le_mul_right (H*m) v₀
    have l := Nat.le_mul_of_pos_left t (logFactor_pos N)
    unfold area at p
    linarith only [e₁,e₂,l,p,y₀,Nat.zero_le t,Nat.zero_le (N*R),Nat.zero_le (N*H*m)]
  apply allowance (b:=10^20) (j:=3) (by decide) (by decide) _ le_rfl
  have q := Nat.mul_le_mul e (Nat.pow_le_pow_left z 2)
  have r := Nat.le_mul_of_pos_left t (show 1 ≤ L^3 from one_le_pow₀ (logFactor_pos N))
  unfold area at p
  linarith only [p,q,r,Nat.zero_le t]

theorem covered (p : a₀ ≤ t) (q : b ≤ 2097152*L) (e : N ≤ v*b^2) (g : H ≤ w*b)
    (h₀ : h ≤ 64*H) (k₀ : j*(2*v*w) ≤ 100000*L*t) :
    100000*f₀*(h*h+h*j)*(logFactor f₀+1)^2 ≤ budget N t := by
  have h₁ : h ≤ 384*H := by omega
  have y : N*(h*h) ≤ a₀ := (Nat.mul_le_mul_left _ ((Nat.mul_le_mul h₁ h₁).trans s.small)).trans s.mass_le
  have z : N*(h*j) ≤ 10^28*L^4*t := by
    calc
      _ ≤ (v*b^2)*((64*(w*b))*j) :=
        Nat.mul_le_mul e (Nat.mul_le_mul_right _ (h₀.trans (Nat.mul_le_mul_left _ g)))
      _ = 32*b^3*(j*(2*v*w)) := by ring
      _ ≤ 32*(2097152*L)^3*(100000*L*t) := by gcongr
      _ ≤ _ := by linarith only [Nat.zero_le (L^4*t)]
  have r := Nat.le_mul_of_pos_left t (show 1 ≤ L^4 from one_le_pow₀ (logFactor_pos N))
  apply le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (logFactor f₀)))
  apply s.pad_log
  rw [mul_add]
  linarith only [p,y,z,r,Nat.zero_le t]
end Scale


end NR15.Gross
