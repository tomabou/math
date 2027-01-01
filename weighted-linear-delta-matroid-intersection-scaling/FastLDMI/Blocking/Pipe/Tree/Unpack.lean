import FastLDMI.Blocking.Pipe.Tree.Boarding

/-! Direct-address decoding is inverse to insertion on all nonpadding vertices. -/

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

@[simp] theorem unpack_place (i : Axes T I) : o.unpack (o.place i) = some i := by
  rcases i with i|i|i
  · have t := (o.terminal i).isLt
    simp [place,unpack,num,t]
  · have t := (o.index i).isLt
    have l : 2*(o.index i).val < 2*o.sizeI := by omega
    simp [place,unpack,l]
  · have t := (o.index i).isLt
    have l : 2*(o.index i).val+1 < 2*o.sizeI := by omega
    have r : (2*(o.index i).val+1)%2 ≠ 0 := by omega
    have v : (2*(o.index i).val+1)/2 = (o.index i).val := by omega
    simp [place,unpack,l,r,v]

theorem injective : Function.Injective o.place := by
  intro i j e
  simpa using congrArg o.unpack e

theorem check (u : Fin N) (i : Axes T I) : o.unpack u = some i ↔ o.place i = u := by
  refine ⟨?_,fun a => a ▸ o.unpack_place i⟩
  unfold unpack
  split
  next h =>
    intro e
    obtain rfl := Option.some.inj e
    apply Fin.ext
    split <;> simp only [place,Equiv.apply_symm_apply] <;> omega
  split
  next h =>
    intro e
    obtain rfl := Option.some.inj e
    apply Fin.ext
    simp only [place,Equiv.apply_symm_apply]
    omega
  simp

theorem within (i : Axes T I) : (o.place i).val < o.num := by
  rcases i with i|i|i
  · have t := (o.terminal i).isLt
    simp only [place,num];omega
  all_goals have t := (o.index i).isLt;simp only [place,num];omega

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
