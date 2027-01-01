import FastLDMI.Blocking.Pipe.Tier.WideColumnProof

/-! Read both strips and the principal minor before each elimination. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section



open OAI.LinearAlgebra.MatrixExponent
open Boarding Format
namespace Wide
variable {r N n C L M G p b u v w m a q k t i j : ℕ} {θ : MM.Kernels}
    {E : MM.Seed} {d : Curve.Sizes} {z : Kit} {x : Curve.Schedule}
    {K : Type} [Field K] [DecidableEq K] {ε : ℝ}

open Physical
open MM.Schur (eliminate)
namespace Shuttle
variable {x : Physical N K} {U : Finset (Fin N)} {A : Sq K N}

def gather (θ : MM.Kernels) (x : Physical N K) (f : Fin k → Fin N) :
    Result (MM.Schur.Parts K N k) :=
  let u := Tall.transpose x.table
  let l := columns θ x.table f
  let r := columns θ u.value f
  let d := tabulate (Bound.given k) (fun i => tabulate (Bound.given k) (fun j =>
    Result.mk (l.value j (f i)) (3*fetch1)))
  let w := tabulate (Bound.given N) (fun i => tabulate (Bound.given k) (fun j =>
    Result.mk (l.value j i + if i=f j then 1 else 0) (3*fetch1+test1+pass1+arith1)))
  let z := tabulate (Bound.given k) (fun i => tabulate (Bound.given N) (fun j =>
    Result.mk (x.coeff (f i) j - r.value i j) (5*fetch1+arith1)))
  ⟨(Matrix.of d.value,Matrix.of w.value,Matrix.of z.value),
    fields 2+callWith 1+u.cost+2*callWith 3+l.cost+r.cost+
      3*callWith 2+d.cost+w.cost+z.cost+produce 3⟩


theorem gather_value (v : MM.Schur.Good θ.wide) (o : 0 < k)
    (x : Physical N K) (f : Fin k → Fin N) :
    (gather θ x f).value = (x.coreAt f,x.leftAt f,x.rightAt f) := by
  simp only [gather,columns_eq v _ o,(Tall.transpose_ok _).2,
    Matrix.of_apply,MM.tabulate_uniform]
  rfl

theorem gather_cost (q : Sharp θ N a C) (x : Physical N K) (o : 0 < k)
    (t : k ≤ N) (h : x.table.pending.length ≤ N) (f : Fin k → Fin N) :
    (gather θ x f).cost ≤ 1500*C*(N*a*max x.table.pending.length k) := by
  have w := columns_cost q x.table o t h f
  have y := columns_cost q (Tall.transpose x.table).value o t (Tall.transposed x h) f
  rw [(Tall.transpose_ok _).1] at y
  have z := Tall.transpose_cost x.table
  have l := le_max_right x.table.pending.length k
  have v : Sweep.Price θ K k a C := q o t
  have u := Nat.mul_le_mul_right k t
  have e := Nat.le_mul_of_pos_right N o
  have s := ((Nat.mul_le_mul_left N l).trans
    (Nat.le_mul_of_pos_right _ v.rate)).trans (Nat.le_mul_of_pos_left _ v.fixed)
  simp only [gather,MM.tabulate_uniform,MM.loopCost,callWith,fields,sendArgs,
    fetch1,pass1,store1,produce,returnArgs,test1,arith1]
  ring_nf at w y u s ⊢
  omega

end Shuttle
end Wide

end
end FastLDMI.Blocking.Tree.Tier
