import FastLDMI.Blocking.Pipe.Tree.Envelope

/-! Both global and local ranks obey their independent square-root bounds. -/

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

theorem ranks (a : Curve.SquareRanks d)
    (h : d.capacity+1 ≤ e*n) (b : d.successes ≤ e^4*(8*min G (p+1)))
    (u : n ≤ m^2) (v : G ≤ w^2) :
    d.globalRank ≤ e*m ∧ d.localRank ≤ 3*e^2*w := by
  have q : d.capacity ≤ e*n := by omega
  have ep : 0 < e := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (Nat.succ_pos _) h)
  constructor
  · rw [← Nat.mul_self_le_mul_self_iff,a.half]
    exact (q.trans (Nat.mul_le_mul_left _ u)).trans
      ((Nat.le_mul_of_pos_left _ ep).trans (le_of_eq (by ring)))
  rw [← Nat.mul_self_le_mul_self_iff,a.square]
  refine b.trans ?_
  have y : 8*min G (p+1) ≤ 9*w^2 :=
    Nat.mul_le_mul (by decide) ((min_le_left ..).trans v)
  exact (Nat.mul_le_mul_left _ y).trans (le_of_eq (by ring))

theorem logarithms (a : Curve.Balanced d) (h : d.capacity+2 ≤ 2^k) (u : k+2 ≤ e) :
    Nat.log 2 (d.side+1)+1 ≤ e ∧ Scalar.searches d.capacity ≤ e := by
  have l := (Nat.le_mul_of_pos_right _ a.top).trans_eq a.slabs
  have t := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k))
  have v := Nat.log_mono_right (b:=2) (show d.side+1 ≤ 2^(k+1) by omega)
  rw [Nat.log_pow (by decide)] at v
  have w := Nat.clog_le_of_le_pow t
  unfold Scalar.searches
  omega

end Format

end
end FastLDMI.Blocking.Tree
