import NR15.Gross.Frame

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

def rate (n a : ℕ) := (n+1)*(a+1)^2*(logFactor n+1)^2
def label (p n d : ℕ) := p + (220*(n+1)*(d+1)+2*(n+1)*(logFactor n+1)^2)

namespace Scale
include s
theorem cubes (q : h ≤ 64*H) (e : R*W ≤ 3*N*H) :
    (W+1)*(h+1)^2 ≤ 4*N*H := by
  have h₂ : h+1 ≤ 384*H := by have := s.pos;omega
  have a := (Nat.mul_le_mul h₂ h₂).trans s.small
  rw [sq]
  apply (Nat.mul_le_mul_left (W+1) a).trans
  linarith only [e,s.wide,Nat.le_mul_of_pos_right N s.pos]

theorem speeds (p : a₀ ≤ t) (q : h ≤ 64*H) (e : R*W ≤ 3*N*H) :
    120000000 * rate W h * m ≤ budget N t := by
  apply allowance (b:=10^11) (j:=2) (by decide) (by decide) _ p
  have g : logFactor W+1 ≤ 11*L := by have := s.log_width e;have := logFactor_pos N;omega
  unfold rate
  have a := Nat.mul_le_mul (s.cubes q e) (Nat.pow_le_pow_left g 2)
  have b := Nat.mul_le_mul_left (L^2) (s.pairs_le (m:=m))
  linarith only [Nat.mul_le_mul_right m a,b,Nat.zero_le (L^2*a₀)]

theorem labels (p : a₀ ≤ t) (q : n ≤ N) (r : d ≤ R) (x : v ≤ N) :
    label v n d ≤ budget N t := by
  apply allowance (b:=1000) (j:=2) (by decide) (by decide) _ p
  have a : n+1 ≤ 2*N := by have := s.np;omega
  have b : d+1 ≤ 2*R := by have := s.rp;omega
  have g : logFactor n+1 ≤ 2*L := by have := logFactor_mono q;have := logFactor_pos N;omega
  have c := Nat.le_mul_of_pos_left a₀ (Nat.pow_pos (n:=2) (logFactor_pos N))
  unfold label
  calc
    _ ≤ N + (220*(2*N)*(2*R)+2*(2*N)*(2*L)^2) := by gcongr
    _ ≤ _ := by
      linarith only [c, s.ab m, s.mass_le (m:=m),Nat.mul_le_mul_left (L^2) (s.ab m)]
end Scale

end NR15.Gross
