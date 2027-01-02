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

namespace Scale
include s
theorem fund_log : logFactor f₀ + 1 ≤ 5*L := by
  have := s.log_fund;have := logFactor_pos N;omega

theorem pad_log {x : ℕ} (h : N*x ≤ 10^29*L^4*t) :
    (logFactor f₀ + 1)*(100000*f₀*x*(logFactor f₀+1)^2) ≤ budget N t := by
  have k := s.fund_log
  apply allowance (b:=12500000*10^29) (j:=8) (by decide) (by decide) _ le_rfl
  calc
    _ = 100000*(logFactor f₀+1)^3*L*(N*x) := by ring
    _ ≤ 100000*(5*L)^3*L*(10^29*L^4*t) := by gcongr
    _ = _ := by ring

theorem line_log {x : ℕ} (h : N*x ≤ 50000*t) :
    100000*f₀*x*(logFactor f₀+1)^2 ≤ budget N t := by
  have k := s.fund_log
  apply allowance (b:=125000000000) (j:=3) (by decide) (by decide) _ le_rfl
  calc
    _ = 100000*(logFactor f₀+1)^2*L*(N*x) := by ring
    _ ≤ 100000*(5*L)^2*L*(50000*t) := by gcongr
    _ = _ := by ring

theorem dense (p : a₀ ≤ t) (g : h ≤ 384*H) (q : w ≤ 56*m+8) :
    (logFactor f₀+1)*(100000*f₀*(h*h+h*w)*(logFactor f₀+1)^2) ≤ budget N t := by
  have r : 1 ≤ L^4 := one_le_pow₀ (logFactor_pos N)
  exact s.pad_log ((s.shape g q).trans (Nat.mul_le_mul (by omega) p))

theorem table (p : a₀ ≤ t) (g : h ≤ 384*H) (q : w ≤ 64*m*H) :
    100000*f₀*(h*h+w+1)*(logFactor f₀+1)^2 ≤ budget N t :=
  s.line_log ((s.branch g q).trans (Nat.mul_le_mul (by decide) p))

theorem register (p : a₀ ≤ t) (v : h ≤ 64*H) (l : w ≤ 64*H + 4*m) :
    1000*(logFactor f₀+1)*h*w*f₀ ≤ budget N t := by
  have b : N*(h*w) ≤ 50000*a₀ := by
    have z := Nat.mul_le_mul_left N (Nat.mul_le_mul v l)
    linarith only [z,Nat.mul_le_mul_left N s.hh,s.mass_le (m:=m),s.pairs_le (m:=m),s.ac m]
  apply allowance (b:=250000000) (j:=2) (by decide) (by decide) _ p
  calc
    _ = 1000*(logFactor f₀+1)*L*(N*(h*w)) := by ring
    _ ≤ 1000*(5*L)*L*(50000*a₀) := by gcongr; exact s.fund_log
    _ = _ := by ring
end Scale


end NR15.Gross
