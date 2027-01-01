import FastLDMI.Blocking.Pipe.Tree.Coarse

/-! Continuity across consecutive choices of the integral base. The enlarged clock loses one factor of the grid base. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Boarding
namespace Format
variable {N n p m r C k b a G L w t i j u v e s H : ℕ}
   {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}
   {K : Type} [Field K] [DecidableEq K] {ε ξ η σ τ : ℝ}

variable {z : Kit}

theorem scale_bounds (h : 0 < r) (p : ℕ) :
    target r p ≤ (scale r p)^(12*r) ∧
    (scale r p)^(12*r) ≤ amplify r * (p+1) * scale r p := by
  have v : p+1 ≤ target r p := by have := (target_low h p).1;omega
  have b : (nextBase r p).value ≤ scale r p := by unfold scale;omega
  obtain ⟨_,d,t⟩ := Curve.coarse_final (by omega : 0 < 12*r) ((Nat.succ_pos p).trans_le v)
  refine ⟨d.trans (Nat.pow_le_pow_left b _),?_⟩
  calc
    (scale r p)^(12*r) = 2^(12*r)*(nextBase r p).value^(12*r) := mul_pow ..
    _ ≤ 2^(12*r)*(2^(12*r)*(8*(p+1)*((12*r+1)*scale r p))) :=
      Nat.mul_le_mul_left _ (t.trans (Nat.mul_le_mul_left _ (target_high h p)))
    _ = _ := by
      rw [← mul_assoc (2^(12*r)) (2^(12*r)),← mul_pow]
      unfold amplify
      norm_num
      ring

theorem scale_power (h : 0 < r) (p : ℕ) :
    (scale r p)^(12*r-1) ≤ amplify r * (p+1) := by
  apply (Nat.mul_le_mul_right_iff (scale_pos r p)).mp
  rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  exact (scale_bounds h p).2

theorem scale_even (h : 0 < r) (p : ℕ) : (scale r p)^(12*r)%2 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  exact dvd_pow (dvd_mul_right 2 _) (by omega)

end Format

end
end FastLDMI.Blocking.Tree
