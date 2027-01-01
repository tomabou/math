import FastLDMI.Blocking.Pipe.Tree.LoadBoard

/-! Two linear passes decode the response as masks on the supplied axes. -/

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

def unload (tt : Axis T) (ll : Axis I) (F : Finset (Fin N)) :=
  let a := Emit.fill tt false fun i =>
    Result.mk (decide (o.place (inl i) ∈ F)) (fields 2+fetch1+2*arith1+fetch1+produce 1)
  let b := Emit.fill ll false fun i =>
    Result.mk (decide (o.place (inr (inl i)) ∈ F)) (fields 2+fetch1+arith1+fetch1+produce 1)
  Result.mk (univ.filter fun i => a.value i,univ.filter fun i => b.value i)
    (callWith 3+a.cost+callWith 3+b.cost+produce 2)

theorem unload_spec (tt : Axis T) (ll : Axis I) (F : Finset (Fin N)) :
    (o.unload tt ll F).value = (o.restoreT F,o.restoreI F) ∧
    (o.unload tt ll F).cost ≤ 50*(tt.len+ll.len)+100 := by
  obtain ⟨x,u⟩ := Emit.fill_spec (n:=20) tt false
    (fun i => Result.mk (decide (o.place (inl i) ∈ F))
      (fields 2+fetch1+2*arith1+fetch1+produce 1)) _ (fun _ => rfl) (fun _ => by dsimp only;decide)
  obtain ⟨y,v⟩ := Emit.fill_spec (n:=20) ll false
    (fun i => Result.mk (decide (o.place (inr (inl i)) ∈ F))
      (fields 2+fetch1+arith1+fetch1+produce 1)) _ (fun _ => rfl) (fun _ => by dsimp only;decide)
  simp only [unload,x,y]
  refine ⟨by simp [restoreT,restoreI],?_⟩
  simp only [produce,fields,pass1,fetch1,store1,returnArgs,arith1] at u v
  scalar_charges

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
