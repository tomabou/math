import NR15.Gross.Area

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
theorem logs : area N R H m ≤ L*area N R H m :=
  Nat.le_mul_of_pos_left _ (logFactor_pos N)
theorem short (v : w ≤ 3*N*R) : 3*(logFactor w+1) ≤ 33*L := by
  have := s.log_mass v;have := logFactor_pos N;omega

theorem deposit (a : n ≤ N) (b : w ≤ 3*N*R) (c : h ≤ 16*H) (x : v ≤ N)
    (d₀ : t ≤ 2*m) (u₀ : y ≤ N*H)
    (r₀ : Q ≤ 56*m+8) (e : Z ≤ 33*L) :
    4*w*Z + 5*(n+1)*(t*h) + 4*(v*(t*h)) + y*Q + y*(32*(t*Z))
      ≤ 5000*L*a₀ := by
  have i : n+1 ≤ 2*N := by have := s.np;omega
  calc
    _ ≤ 4*(3*N*R)*(33*L) + 5*(2*N)*(2*m*(16*H)) + 4*(N*(2*m*(16*H))) +
        (N*H)*(56*m+8) + (N*H)*(32*(2*m*(33*L))) := by gcongr
    _ ≤ _ := by
      have f := s.logs (m:=m)
      have p := Nat.mul_le_mul_left L ((show N*R ≤ a₀ from Nat.le_add_right ..))
      have q := Nat.mul_le_mul_left L ((show N*H*m ≤ a₀ from Nat.le_add_left ..))
      have v₀ := Nat.mul_le_mul_left N s.hr
      linarith only [f,p,q,v₀,(show N*R ≤ a₀ from Nat.le_add_right ..),(show N*H*m ≤ a₀ from Nat.le_add_left ..)]

theorem charge (a : v ≤ N) (b : w ≤ 67*L) (c : h ≤ 16*H) :
    8*(2*m*(v*(w*h))) ≤ 20000*L*a₀ := by
  calc
    _ ≤ 8*(2*m*(N*(67*L*(16*H)))) := by gcongr
    _ ≤ _ := by linarith only [Nat.mul_le_mul_left L ((show N*H*m ≤ a₀ from Nat.le_add_left ..)),Nat.zero_le (L*a₀)]

theorem visit (a : n ≤ N) (b : h ≤ 16*H) (c : t ≤ 2*m) :
    2*(t*h)*(n+1+h) + h*(n*h)+n+1 ≤ 2000*a₀ := by
  have u : n+1+h ≤ 18*N := by have := s.np; have := s.hn;omega
  calc
    _ ≤ 2*(2*m*(16*H))*(18*N)+(16*H)*(N*(16*H))+N+1 := by gcongr
    _ ≤ _ := by
      have p := Nat.mul_le_mul_left N s.hh
      linarith only [s.ac m,s.ab m,(show N*H*m ≤ a₀ from Nat.le_add_left ..),(show N*R ≤ a₀ from Nat.le_add_right ..),p]

theorem expand (a : n ≤ N) (b : h ≤ 16*H) (c : t ≤ 2*m*h) :
    t*n ≤ 32*a₀ := by
  calc
    _ ≤ 2*m*(16*H)*N := Nat.mul_le_mul (c.trans (Nat.mul_le_mul_left _ b)) a
    _ ≤ _ := by linarith only [(show N*H*m ≤ a₀ from Nat.le_add_left ..)]

end Scale


end NR15.Gross
