import FastLDMI.Blocking.Pipe.Tree.Locate

/-! Scatter the scalar inputs into the dense padded matrix using the charged directory. -/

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

abbrev MapAt (T I : Type) (N : ℕ) := Fin N → Option (Axes T I)

def fetchEntry (e : MapAt T I N) (A : Mat (Axes T I) K) (i j : Fin N) : Result K :=
  match e i,e j with
  | some a, some b => ⟨A a b,2*fetch1+2*readNode 1+2*fetch1+produce 1⟩
  | _,_ => ⟨0,2*fetch1+2*readNode 1+pass1+produce 1⟩

theorem fetchEntry_spec (e : MapAt T I N) (A : Mat (Axes T I) K) (i j : Fin N) :
    (fetchEntry e A i j).value = entry A (e i) (e j) ∧
    (fetchEntry e A i j).cost ≤ 30 := by
  unfold fetchEntry
  cases e i <;> cases e j <;> exact ⟨rfl,by scalar_charges⟩

def padTable (e : MapAt T I N) (A : Mat (Axes T I) K) :=
  let y := tabulate (Bound.given N) fun i =>
    tabulate (Bound.given N) (fetchEntry e A i)
  Result.mk (Matrix.of y.value) (callWith 2+y.cost+produce 1)

theorem padTable_spec (A : Mat (Axes T I) K) :
    (padTable o.unpack A).value = o.pad A ∧
    (padTable o.unpack A).cost ≤ 60*(N+1)^2 := by
  have h (i : Fin N) := MM.tabulate_spec (Bound.given N)
    (fetchEntry o.unpack A i) (fun j => (fetchEntry_spec o.unpack A i j).2)
  obtain ⟨e,q⟩ := MM.tabulate_spec (Bound.given N)
    (fun i => tabulate (Bound.given N) (fetchEntry o.unpack A i)) (fun i => (h i).2)
  simp only [padTable,e,fun i => (h i).1,fun i j => (fetchEntry_spec o.unpack A i j).1]
  refine ⟨rfl,?_⟩
  unfold MM.loopCost at q
  simp only [callWith,fields,sendArgs,pass1,produce,returnArgs,fetch1,store1]
  ring_nf at q ⊢
  omega

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
