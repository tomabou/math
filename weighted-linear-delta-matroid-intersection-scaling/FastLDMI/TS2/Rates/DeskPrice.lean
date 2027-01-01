import FastLDMI.TS2.Rates.CorePrice

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates
open Numeric.Dispatch Scaling
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {q : Global.Arithmetic δ}

namespace Account
variable (x : Account q N h C L) (y : L ≤ u)
include x y

theorem dim_le (a c : ℕ) : a+1 ≤ u*span a c :=
  (dim a c).trans ((x.paid _ _).trans (Nat.mul_le_mul_right _ y))

theorem core (p : 0 < m) (s : m ≤ a)
    (e : b ≤ u*mass m c) :
    selection a m N b C ≤ fee u a c*m := by
  have i := strip_amount x.rate x.coins m c
  have j := trim_amount x.base x.coins m c
  have k := Nat.mul_le_mul_right (mass m c) y
  have l := Nat.mul_le_mul_left u (local_mass p s c)
  have f := Nat.mul_le_mul (x.dim_le y a c) (show 1 ≤ m from p)
  unfold selection Select.payment Oracle.fee fee
  linarith only [i,j,k,l,e,f,Nat.zero_le a]

theorem tuning (p : 0 < m) (s : m ≤ a) (c : ℕ) :
    (Scalar.tune N m).time ≤ fee u a c*m := by
  have v := (Scalar.tune_spec x.pos m).2
  have i := Nat.mul_le_mul (x.dim_le y a c) (show 1 ≤ m from p)
  have j := Nat.mul_le_mul (x.levels.trans y)
    (Nat.mul_pos (show 0 < span a c from lt_of_lt_of_le (Nat.succ_pos _) (dim _ _)) p)
  unfold fee
  linarith only [v,i,j,s,Nat.zero_le a,Nat.zero_le m]

theorem cover (a c : ℕ) : 10000*L*span a c ≤ fee u a c :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) y)

end Account

end Rates
end
end FastLDMI.TS2
