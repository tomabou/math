import FastLDMI.TS2.Rates.Span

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

theorem root_small (p : 0 < n) (e : n ≤ 16*m) : root n ≤ 16*root m := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  exact (root_sq p).trans (by have := root_cover m;omega)

theorem eighth_small (p : 0 < n) (e : n ≤ 16*m) : eighth n ≤ 16*eighth m :=
  root_small (root_pos _) (root_small (root_pos _) (root_small p e))

theorem quarter_small (p : 0 < n) (e : n ≤ 16*m) : quarter n ≤ 32*root m :=
  (quarter_le n).trans (by have := root_small p e;omega)

theorem row_bounds (m : ℕ) : 0 < rows m ∧ rows m ≤ 16*(m+1) := by unfold rows;omega

theorem expand (p : 0 < n) (e : n ≤ 16*(m+1)) (c : ℕ) :
    n^2*root n*(eighth n+c) ≤ 65536*mass m c := by
  have g : eighth n+c ≤ 16*(eighth (m+1)+c) := by have := eighth_small p e;omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left e 2) (root_small p e)) g).trans
  unfold mass
  exact le_of_eq (by ring)

theorem packed (m c : ℕ) : (rows m)^2*stride m ≤ 65536*mass m c := by
  rw [stride,← mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ c)).trans
    (expand (row_bounds m).1 (row_bounds m).2 c)

theorem packages (m c : ℕ) : (rows m)^2 * quarter (rows m) ≤ 131072*mass m c := by
  have h : quarter (rows m) ≤ 2*stride m :=
    (quarter_le _).trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ (eighth_pos _)))
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 2 (packed m c)).trans_eq (by ring)

theorem block_mass (m c : ℕ) : mass (block m) c ≤ 65536*mass m c :=
  expand (Nat.succ_pos _) (by unfold block;omega) c

theorem strip_cover (m : ℕ) : rows m*quarter (rows m) ≤ (stride m)^2 := by
  rw [stride,mul_pow]
  exact Nat.mul_le_mul (root_cover _) (root_cover _)

end Rates
end
end FastLDMI.TS2
