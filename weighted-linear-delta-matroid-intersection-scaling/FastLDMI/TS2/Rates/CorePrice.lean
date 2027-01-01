import FastLDMI.TS2.Rates.Family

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

def fee (u a c : ℕ) := 10000000*u*span a c

def selection (a m N b C : ℕ) :=
  Select.payment a b (3*C) (rows m) (depth N) (stride m) (9*C*quarter (rows m)) +
  (Strip.rate (3*C) (depth N)+530)*(rows m)^2*stride m

theorem strip_amount (p : Strip.rate (3*C) (depth N) ≤ L) (g : 1000000 ≤ L) (m c : ℕ) :
    (Strip.rate (3*C) (depth N)+220)*(rows m)^2*stride m +
    (Strip.rate (3*C) (depth N)+530)*(rows m)^2*stride m ≤
    200000*L*mass m c := by
  have z : (Strip.rate (3*C) (depth N)+220)+(Strip.rate (3*C) (depth N)+530) ≤ 3*L := by omega
  rw [←add_mul,←add_mul,mul_assoc]
  exact (Nat.mul_le_mul z (packed m c)).trans (by
    rw [←mul_assoc,mul_right_comm (3:ℕ)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem trim_amount (p : C ≤ L) (g : 1000000 ≤ L) (m c : ℕ) :
    (1300+2*(9*C*quarter (rows m)))*(rows m)^2 ≤ 3000000*L*mass m c := by
  have z : 1300+2*(9*C*quarter (rows m)) ≤ 20*L*quarter (rows m) := by
    have r : 0 < quarter (rows m) := root_pos _
    have i := Nat.mul_le_mul_right (quarter (rows m)) p
    have j := Nat.le_mul_of_pos_right L r
    linarith only [i,j,g]
  refine (Nat.mul_le_mul_right _ z).trans ?_
  rw [mul_assoc,mul_comm (quarter _)]
  exact (Nat.mul_le_mul_left _ (packages m c)).trans (by
    rw [←mul_assoc,mul_right_comm (20:ℕ)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end Rates
end
end FastLDMI.TS2
