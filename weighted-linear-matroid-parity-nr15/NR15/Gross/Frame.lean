import NR15.Gross.Weight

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

def budget (N z : ℕ) := 10^40 * (logFactor N)^12 * z

theorem allowance (q : b ≤ 10^40) (y : j ≤ 12) (k : w ≤ b * L^j * v) (u : v ≤ t) :
    w ≤ budget N t :=
  k.trans (Nat.mul_le_mul (Nat.mul_le_mul q (Nat.pow_le_pow_right (logFactor_pos _) y)) u)

theorem pay (q : b ≤ 10^40) (k : w ≤ b * v) (u : v ≤ t) :
    w ≤ budget N t :=
  allowance (j:=0) q (by decide) (by simpa using k) u

theorem paid (u : v ≤ t) : v ≤ budget N t :=
  pay (b:=1) (by decide) (by simp) u

theorem enlarged (q : b ≤ 10^40) (k : w ≤ b * L * v) (u : v ≤ t) :
    w ≤ budget N t :=
  allowance (j:=1) q (by decide) (by simpa using k) u

namespace Scale
include s

theorem mass_le : N*R ≤ a₀ := Nat.le_add_right ..
theorem pairs_le : N*H*m ≤ a₀ := Nat.le_add_left ..
theorem light (u₀ : u ≤ N) (v₀ : v ≤ R) (q : w ≤ 4*m) (e : b ≤ 8*L)
    (r₀ : a₀ ≤ t) : u * (w+v+1)*b ≤ budget N t := by
  apply enlarged (b:=48) (by decide) _ r₀
  have r : u*(w+v+1) ≤ 6*a₀ := by
    calc
      _ ≤ N*(4*m+R+1) := by gcongr
      _ ≤ _ := by linarith only [s.ab m,s.am m,s.mass_le (m:=m)]
  exact (Nat.mul_le_mul r e).trans (by apply le_of_eq;ring)

theorem shape {d₀ : ℕ} (g : d₀ ≤ 384*H) (q : w ≤ 56*m+8) :
    N * (d₀*d₀ + d₀*w) ≤ 50000*a₀ := by
  have z := Nat.mul_le_mul_left N ((Nat.mul_le_mul g g).trans s.small)
  have p := Nat.mul_le_mul_left N (Nat.mul_le_mul g q)
  have u := Nat.mul_le_mul_left N s.hr
  linarith only [p,z,u,s.pairs_le (m:=m),s.mass_le (m:=m),s.ac m]

theorem branch (g : h ≤ 384*H) (q : w ≤ 64*m*H) :
    N*(h*h+w+1) ≤ 100*a₀ := by
  have z := Nat.mul_le_mul_left N ((Nat.mul_le_mul g g).trans s.small)
  have p := Nat.mul_le_mul_left N q
  linarith only [s.ab m,p,z,s.pairs_le (m:=m),s.mass_le (m:=m)]
end Scale


end NR15.Gross
