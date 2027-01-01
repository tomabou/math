import FastLDMI.Blocking.Pipe.Tree.PadTable

/-! Construct all immutable ordinary, terminal and hub arrays with explicit scalar loops. -/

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

def termBit (live : Finset T) : Option (Axes T I) → Result Bool
  | some (inl i) => ⟨decide (i ∈ live),fetch1+2*readNode 1+fetch1+produce 1⟩
  | _ => ⟨false,fetch1+2*readNode 1+pass1+produce 1⟩

theorem termBit_spec (live : Finset T) (u : Option (Axes T I)) :
    ((termBit live u).value = true ↔ ∃ i ∈ live, u = some (inl i)) ∧
    (termBit live u).cost ≤ 24 := by
  rcases u with _|i|i
  all_goals simp only [termBit];constructor
  all_goals first | solve | simp | scalar_charges

def termMask (e : MapAt T I N) (live : Finset T) :=
  let t := tabulate (Bound.given N) fun i => termBit live (e i)
  Result.mk (MM.Schur.mask t.value) (callWith 2+t.cost+produce 1)

theorem termMask_spec (S : Finset T) :
    (termMask o.unpack S).value = o.terms S ∧ (termMask o.unpack S).cost ≤ 40*N+20 := by
  obtain ⟨e,w⟩ := MM.tabulate_spec (Bound.given N) (fun i => termBit S (o.unpack i))
    (fun i => (termBit_spec S _).2)
  simp only [termMask,e]
  refine ⟨?_,?_⟩
  · ext i
    simp [MM.Schur.mask,(termBit_spec S _).1,o.check,terms]
  unfold MM.loopCost at w
  scalar_charges

def hubTable (N : ℕ) := tabulate (Bound.given N) fun i =>
  Result.mk (anchor i) (2*arith1+produce 1)

theorem hubs (N : ℕ) : (hubTable N).value = anchor ∧ (hubTable N).cost ≤ 20*N+10 := by
  simp only [hubTable,MM.tabulate_uniform,MM.loopCost]
  exact ⟨trivial,by scalar_charges⟩

def pairMask :=
  let v := tabulate (Bound.given N) fun i =>
    Result.mk (decide (i.val < 2*o.sizeI)) (fetch1+arith1+test1+produce 1)
  Result.mk (MM.Schur.mask v.value) (callWith 2+v.cost+produce 1)

theorem marked : o.pairMask.value = o.pairs univ ∧ o.pairMask.cost ≤ 20*N+20 := by
  simp only [pairMask,MM.tabulate_uniform,MM.loopCost]
  exact ⟨by ext;simp [MM.Schur.mask],by scalar_charges⟩

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
