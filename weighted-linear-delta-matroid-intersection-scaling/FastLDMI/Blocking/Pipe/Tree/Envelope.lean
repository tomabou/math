import FastLDMI.Blocking.Pipe.Tree.Space

/-! A scalar envelope for all grid rounding losses. Only the analysis uses this value. -/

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

def factor (r C : ℕ) := amplify r + C + 12000*(r+1)+10
def envelope (r C p : ℕ) := factor r C * scale r p

structure Fits (d : Curve.Sizes) (x : Curve.Schedule) (C k e n m w : ℕ) : Prop where
  pos : 0 < e
  input : 0 < n
  axis : 0 < m
  bound : 0 < w
  area : d.capacity+1 ≤ e*n
  root : d.globalRank ≤ e*m
  localRoot : d.localRank ≤ 3*e^2*w
  price : C+2000 ≤ e
  coarse : x.base ≤ e
  height : k+2 ≤ e
  side : Nat.log 2 (d.side+1) + 1 ≤ e
  searches : Scalar.searches d.capacity ≤ e

theorem envelope_data (r C p : ℕ) :
    let e := envelope r C p
    let b := scale r p
    0 < e ∧ b ≤ e ∧ C*b+2000 ≤ e ∧ 12*r*b+4 ≤ e ∧
      amplify r * b + 1 ≤ e ∧ 2000*r+2000 ≤ e := by
  have a := scale_pos r p
  have v := Nat.le_mul_of_pos_right r a
  simp only [envelope,factor]
  ring_nf
  omega

theorem area_bound (z : Kit) (C : ℕ) (h : p+1 ≤ n) (G : ℕ) :
    (sizes z p G).capacity+1 ≤ envelope z.depth C p * n := by
  have y := Nat.mul_le_mul_right n (envelope_data z.depth C p).2.2.2.2.1
  have w := Nat.mul_le_mul_left (amplify z.depth * scale z.depth p) h
  have t := (scale_bounds z.pos p).2
  rw [capacity]
  rw [mul_right_comm _ (p+1)] at t
  rw [add_mul,one_mul] at y
  omega

end Format

end
end FastLDMI.Blocking.Tree
