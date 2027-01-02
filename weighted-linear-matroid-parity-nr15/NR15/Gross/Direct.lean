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

def direct (n d h w l : ℕ) := n*d + n*(h*l+1) + d*(w*l+1) + 1

namespace Scale
include s
theorem steps (p : a₀ ≤ t) (q : n ≤ N) (r : d ≤ R) (b₁ : h ≤ 64*H)
    (r₁ : R*W ≤ 3*N*H) : direct n d h W (148*m) ≤ budget N t := by
  apply pay (b:=12000) (by decide) _ p
  unfold direct
  calc
    _ ≤ N*R + N*(64*H*(148*m)+1)+R*(W*(148*m)+1)+1 := by gcongr
    _ ≤ _ := by
      linarith only [Nat.mul_le_mul_right m r₁, s.mass_le (m:=m),s.pairs_le (m:=m),
        s.ac m,s.ab m,s.wide]

theorem trials (p : a₀ ≤ t) (q : n ≤ N) (r : v ≤ 16*H) (b₁ : h ≤ 64*H) :
    direct v n (6*h) 0 n ≤ budget N t := by
  apply pay (b:=10000) (by decide) _ p
  unfold direct
  calc
    _ ≤ 16*H*N + 16*H*(6*(64*H)*N+1)+N*(0*N+1)+1 := by gcongr
    _ ≤ _ := by
      linarith only [Nat.mul_le_mul_left N s.hh, Nat.mul_le_mul_left N s.hr, s.hn,
        s.mass_le (m:=m),s.ac m,s.ab m]

end Scale

end NR15.Gross
