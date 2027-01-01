import FastLDMI.Blocking.Pipe.Tree.Select

/-! Decode a padded address by a fixed number of arithmetic operations and one inverse-array access. -/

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

def locate (u : Fin N) : Result (Option (Axes T I)) :=
  let c := fields 4+arith1+test1
  if h : u.val < 2*o.sizeI then
    let i := o.index.symm ⟨u.val / 2,by omega⟩
    ⟨some (inr (if u.val%2 = 0 then inl i else inr i)),
      c+arith1+fetch1+arith1+test1+3*formNode 1+produce 1⟩
  else if p : u.val < o.num then
    ⟨some (inl (o.terminal.symm ⟨u.val - 2*o.sizeI,by unfold num at p;omega⟩)),
      c+arith1+test1+arith1+fetch1+2*formNode 1+produce 1⟩
  else ⟨none,c+arith1+test1+formNode 0+produce 1⟩

theorem locate_spec (u : Fin N) :
    (o.locate u).value = o.unpack u ∧ (o.locate u).cost ≤ 40 := by
  simp only [locate,unpack]
  split
  · exact ⟨rfl,by scalar_charges⟩
  split <;> exact ⟨rfl,by scalar_charges⟩

def directory := tabulate (Bound.given N) o.locate

theorem directory_spec : o.directory.value = o.unpack ∧ o.directory.cost ≤ 50*N+10 := by
  obtain ⟨v,w⟩ := MM.tabulate_spec _ _ (fun i => (o.locate_spec i).2)
  exact ⟨v.trans (funext fun _ => (o.locate_spec _).1),w.trans (by unfold MM.loopCost;omega)⟩

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
