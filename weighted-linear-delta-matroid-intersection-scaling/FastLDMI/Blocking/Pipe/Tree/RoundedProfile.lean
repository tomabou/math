import FastLDMI.Blocking.Pipe.Tree.ScaleBounds

/-! Rounded tile sizes at the first adequate level support all charged period operations. -/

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

theorem base (z : Kit) (p G : ℕ) : (schedule z p G).base = scale z.depth p := by
  rw [configured]

theorem precision (z : Kit) (p G : ℕ) :
    (schedule z p G).point.granularity = z.depth := by rw [configured];rfl

theorem rounded (a : HasRates z C) (p : ℕ) (g : 0 < G) :
    Curve.Rounded ((scale z.depth p)^(12*z.depth)) (want G p) z.depth
      (C*scale z.depth p) (schedule z p G) := by
  let b := scale z.depth p
  let r := z.depth
  have t := (target_low z.pos p).1.trans (scale_bounds z.pos p).1
  have e : 0 < want G p := Nat.mul_pos (by decide) (lt_min g (Nat.succ_pos _))
  have u : want G p ≤ 1*(b^4)^(3*r) := by
    rw [one_mul,← pow_mul,show 4*(3*r)=12*r by omega]
    exact (Nat.mul_le_mul_left _ (min_le_right ..)).trans t
  let i := (MM.Bank.seek (3*r) (want G p) 1 (b^4)).value
  have d := MM.Bank.seek_spec (3*r) (want G p) 1 (b^4) u
  have bp := scale_pos r p
  have w := menu_up a.tiles (Nat.le_mul_of_pos_right C bp)
  rw [configured]
  refine ⟨rfl,w i,bp,le_rfl,Nat.le_mul_of_pos_left _ (by positivity),?_,?_⟩
  · change want G p ≤ b^(4*i.val)
    rw [pow_mul]
    simpa only [one_mul] using d.1
  change b^(4*i.val) ≤ b^4 * want G p
  rw [pow_mul]
  by_cases l : i.val = 0
  · rw [l,pow_zero]
    exact Nat.mul_pos (pow_pos bp _) e
  have j : (b^4)^(i.val-1) < want G p := by
    simpa only [one_mul] using d.2 (show 0 < i.val by omega)
  conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr l),pow_succ']
  exact Nat.mul_le_mul_left _ j.le

end Format

end
end FastLDMI.Blocking.Tree
