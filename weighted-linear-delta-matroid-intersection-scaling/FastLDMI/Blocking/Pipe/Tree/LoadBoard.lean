import FastLDMI.Blocking.Pipe.Tree.PadMasks

/-! The physical entry point copies only after the orderings of the two user axes have been materialized. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Sum
namespace Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] {N k C G L p q m n r t i j w a b : ℕ}
  {A : Mat (Axes T I) K} {live S P : Finset T} {U V : Finset I}
  {F H R : Finset (Fin N)} {u v : Fin N} {tt : Axis T} {ll : Axis I}
  {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}

namespace Board
variable (o : Board T I N)

structure Input (N : ℕ) (K : Type) where
  A : Sq K N
  g : Fin N → Fin N
  S : Finset (Fin N)
  R : Finset (Fin N)

def load (A : Mat (Axes T I) K) (live : Finset T) :=
  let d := o.directory
  let m := padTable d.value A
  let h := hubTable N
  let s := termMask d.value live
  let r := o.pairMask
  Result.mk (Input.mk m.value h.value s.value r.value)
    (callWith 1+d.cost+callWith 2+m.cost+callWith 1+h.cost+callWith 2+s.cost+
      callWith 1+r.cost+produce 4)

theorem load_spec (A : Mat (Axes T I) K) (live : Finset T) :
    (o.load A live).value = ⟨o.pad A,anchor,o.terms live,o.pairs univ⟩ ∧
    (o.load A live).cost ≤ 300*(N+1)^2 := by
  obtain ⟨q,x⟩ := o.directory_spec
  obtain ⟨p,a⟩ := o.padTable_spec A
  obtain ⟨y,b⟩ := hubs N
  obtain ⟨z,c⟩ := o.termMask_spec live
  obtain ⟨w,r⟩ := o.marked
  simp only [load,q,p,y,z,w]
  refine ⟨trivial,?_⟩
  simp only [callWith,fields,sendArgs,pass1,produce,returnArgs,fetch1,store1]
  ring_nf at a ⊢
  omega

def makeBoard (tt : Axis T) (ll : Axis I) (p : 2*ll.len + tt.len ≤ N) :=
  let t := Emit.axisCode tt
  let d := Emit.axisCode ll
  Result.mk (Board.mk _ _ t.value d.value p)
    (2*fetch1+callWith 1+t.cost+callWith 1+d.cost+produce 4)

theorem make_time (tt : Axis T) (ll : Axis I) (p : 2*ll.len + tt.len ≤ N) :
    (makeBoard tt ll p).cost ≤ 100*N+100 := by
  have l := Emit.axisCode_work ll
  have t := Emit.axisCode_work tt
  simp only [makeBoard]
  scalar_charges

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
