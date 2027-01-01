import FastLDMI.Blocking.Pipe.Tier.WideParts

/-! Compute and retain the low-rank update without a full-table flush. -/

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

def make (θ : MM.Kernels)
    (x : Physical N K) (f : Fin k → Fin N) : Result (Update K N k) :=
  let p := gather θ x f
  let d := eliminate θ.wide p.value.1
  let e := thin θ.wide p.value.2.1 d.value.1
  let y := factors e.value p.value.2.2
  ⟨⟨d.value.1,e.value,p.value.2.2,y.value⟩,fetch1+
    callWith 3+p.cost+fields 3+callWith 2+d.cost+fetch1+callWith 3+e.cost+
    callWith 2+y.cost+produce 4⟩


theorem make_same (v : MM.Schur.Good θ.wide) (o : 0 < k) (x : Physical N K)
    (f : Fin k → Fin N) : (make θ x f).value = (action θ.wide x f).value := by
  simp only [make,action,fetchParts_eq,gather_value v o]

theorem make_cost (q : Sharp θ N a C) (x : Physical N K)
    (o : 0 < k) (t : k ≤ N) (h : x.table.pending.length ≤ N) (f : Fin k → Fin N) :
    (make θ x f).cost ≤ 2400*C*(N*a*max x.table.pending.length k) := by
  have u := gather_cost q x o t h f
  have v : Sweep.Price θ K k a C := q o t
  have r := v.solver (x.coreAt f)
  have m := Sweep.fee v t
  have w := factors_time (x.leftAt f*(eliminate θ.wide (x.coreAt f)).value.1) (x.rightAt f)
  have i := Nat.mul_le_mul_left C (Nat.mul_le_mul_right a (Nat.mul_le_mul_right k t))
  have y := (Nat.le_mul_of_pos_right (N*k) v.rate).trans
    (Nat.le_mul_of_pos_left _ v.fixed)
  have j := Nat.le_mul_of_pos_right N o
  have z := Nat.mul_le_mul_left (C*N*a) (le_max_right x.table.pending.length k)
  simp only [make,gather_value v.good o,thin_eq v.good o,callWith,fields,sendArgs,
    fetch1,pass1,store1,produce,returnArgs]
  ring_nf at u r m i w y z ⊢
  omega

def batch (θ : MM.Kernels)
    (x : Physical N K) (U : Finset (Fin N)) :=
  let d := flags U
  let e := compact d.value
  let l := make θ x e.value.index
  let m := concat l.value.terms x.table.pending
  let y : Physical N K := ⟨⟨x.table.base,m.value⟩,x.coeff⟩
  Result.mk (y,Physical.Packet.mk _ e.value.index l.value)
    (callWith 1+d.cost+callWith 1+e.cost+fields 2+callWith 3+l.cost+
      fields 2+fields 4+callWith 2 +m.cost+
      produce 2+produce 2+produce 3+produce 2)




end Shuttle
end Wide

end
end FastLDMI.Blocking.Tree.Tier
