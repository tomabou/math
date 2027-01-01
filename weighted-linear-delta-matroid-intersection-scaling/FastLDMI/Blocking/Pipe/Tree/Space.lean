import FastLDMI.Blocking.Pipe.Tree.Sizes

/-! The first-level decomposition, logarithmic recursions and all successful speculative suffixes fit simultaneously in the allocated clock. -/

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

theorem room (a : HasRates z C) (p : ℕ) (v : 0 < G) :
    Room (sizes z p G) p (depth z p) G := by
  have y := balanced z p G
  have h := (hits a p v).1
  have u := ((target_low z.pos p).2.trans (scale_bounds z.pos p).1).trans_eq (capacity z p G).symm
  have t := (Nat.mul_le_mul_left (sizes z p G).trail h).trans_eq y.lines
  refine ⟨?_,?_,?_,?_,by omega⟩
  · rw [capacity]
    exact scale_even z.pos p
  · rw [capacity]
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right ..)
  · have b := y.localPos.trans_le y.rank
    exact y.high
  rw [mul_left_comm _ 8] at t
  rw [mul_assoc 2]
  omega

theorem setup_fee (z : Kit) (p G : ℕ) :
    setup z p G ≤ (2000*z.depth+2000)*((sizes z p G).capacity+1) := by
  have h := (scale_bounds z.pos p).1.trans_eq (capacity z p G).symm
  have m := (target_low z.pos p).1
  have n := configure_time z p G
  have t := Curve.dimensions_cost (schedule z p G)
  rw [precision] at t
  have y := Nat.mul_le_mul_right (200*z.depth+250)
    (show target z.depth p+p+1 ≤ 2*((sizes z p G).capacity+1) by omega)
  have b := n.trans y
  simp only [setup,fetch1,arith1,callWith,fields,sendArgs,produce,returnArgs,pass1,store1]
  ring_nf at b ⊢
  omega

end Format

end
end FastLDMI.Blocking.Tree
