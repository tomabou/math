import FastLDMI.TS2.Rates.Clock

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
variable (x : Account q N h C L)
include x

theorem wide (s : a ≤ 12*N) (c : ℕ) (K : Type) [Field K]
    (i : n ≤ a) (j : m ≤ a) (k : l ≤ a) :
    TimeSplit.time q.kernels.menu K n m l ≤ 2*L*span a c*(l+m+1) := by
  have b := (x.localize s (show a+1 ≤ 16*(a+1) by omega)).2.trans x.base
  refine (TimeSplit.wide q.valid.menu q.fleet.sign K (Nat.succ_pos a)
    (Nat.le_succ_of_le i) (Nat.le_succ_of_le j) (Nat.le_succ_of_le k)
    (quarter_cover _)).trans ?_
  calc
    _ ≤ L*(a+1)*((l+m+1)*(2*root (a+1))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ b) (Nat.mul_le_mul_left _ (quarter_le _))
    _ = 2*L*((a+1)*root (a+1))*(l+m+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (space a c))

theorem relax (s : a ≤ 12*N) (c : ℕ) (K : Type) [Field K] :
    ∃ b, Chip.Limit K q.kernels.wide q.kernels.menu (a+2) b ∧
      (1400+3*b)*(a+2) ≤ 10000*L*span a c := by
  have f := (x.localize s (show 3*(a+2) ≤ 16*(a+1) by omega)).1
  have t := (x.localize s (show a+2 ≤ 16*(a+1) by omega)).2
  refine ⟨_,Chip.limits q.valid.schur q.valid.menu q.fleet.sign (quarter_cover _) f t K,?_⟩
  have v := quarter_small (show 0 < 3*(a+2) by omega) (show 3*(a+2) ≤ 16*(a+1) by omega)
  have r := Nat.mul_le_mul x.base v
  have p : 1 ≤ L*root (a+1) := Nat.mul_pos (by have := x.coins;omega) (root_pos _)
  have z : 1400+3*(80+9*C*quarter (3*(a+2))) ≤ 5000*(L*root (a+1)) := by
    linarith only [p,r]
  apply (Nat.mul_le_mul z (show a+2 ≤ 2*(a+1) by omega)).trans
  apply le_trans _ (Nat.mul_le_mul_left _ (space a c))
  exact le_of_eq (by ring)

end Account

end Rates
end
end FastLDMI.TS2
