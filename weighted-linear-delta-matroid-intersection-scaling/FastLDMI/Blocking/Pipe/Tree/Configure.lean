import FastLDMI.Blocking.Pipe.Tree.Format

/-! Choose an even base and the first level covering eight times the clipped goal. All powers and the level comparison are themselves charged. -/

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

def configure (z : Kit) (p G : ℕ) :=
  let D := 12*z.depth
  let a := Curve.coarse D (p+1) (p+1)
  let u := 8*(p+1)*(D*a.value+1)
  let c := Curve.coarse D u u
  let b := 2*c.value
  let t := MM.Bank.repeated b 4
  let j := MM.Bank.seek (3*z.depth) (8*min G (p+1)) 1 t.value
  let x := Curve.Schedule.mk (Curve.atLevel z.pos j.value) b (z.menu j.value)
  Result.mk x (fields 3+2*arith1+callWith 3+a.cost+4*arith1+callWith 3+c.cost+
    arith1+callWith 2+t.cost+2*arith1+test1+callWith 4+j.cost+fetch1+produce 2+produce 3)

def schedule (z : Kit) (p G : ℕ) := (configure z p G).value

theorem configured (z : Kit) (p G : ℕ) :
    schedule z p G =
      let b := scale z.depth p
      let j := (MM.Bank.seek (3*z.depth) (want G p) 1 (b^4)).value
      Curve.Schedule.mk (Curve.atLevel z.pos j) b (z.menu j) := by
  simp only [schedule,configure,MM.Bank.repeated_eq]
  rfl

theorem configure_time (z : Kit) (p G : ℕ) :
    (configure z p G).cost ≤ (target z.depth p + p + 1)*(200*z.depth + 250) := by
  have h := MM.Bank.seek_cost (3*z.depth) (want G p) 1 ((scale z.depth p)^4)
  unfold want clamped scale nextBase target initBase at h
  simp only [configure,MM.Bank.repeated_eq,Curve.coarse_time,fields,callWith,sendArgs,produce,
    returnArgs,fetch1,store1,pass1,arith1,test1]
  unfold target initBase
  ring_nf at h ⊢
  omega

end Format

end
end FastLDMI.Blocking.Tree
