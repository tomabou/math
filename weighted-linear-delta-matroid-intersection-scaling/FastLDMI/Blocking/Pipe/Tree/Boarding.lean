import FastLDMI.Blocking.Pipe.Tree.Execution

/-! An injective embedding of the two finite input axes. Adjacent pairs occupy the leading physical slots. -/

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

structure Board (T I : Type) (N : ℕ) where
  sizeT : ℕ
  sizeI : ℕ
  terminal : T ≃ Fin sizeT
  index : I ≃ Fin sizeI
  bound : 2*sizeI+sizeT ≤ N

def anchor (u : Fin N) : Fin N :=
  ⟨2*(u.val/2),by have := u.isLt;omega⟩

theorem anchored (e : N%2 = 0) : Binary (anchor (N:=N)) := by
  refine ⟨fun i => Fin.ext ?_,fun i => ?_⟩
  · simp only [anchor];omega
  have h := i.isLt
  refine ⟨⟨2*(i.val/2)+1,by omega⟩,?_,?_⟩
  · simp only [anchor,Fin.ext_iff,ne_eq];omega
  intro j a
  simp only [anchor,Fin.ext_iff,ne_eq] at a ⊢
  omega

namespace Board

def num (r : Board T I N) := 2*r.sizeI+r.sizeT

def place (r : Board T I N) : Axes T I → Fin N
  | inl i => ⟨2*r.sizeI+(r.terminal i).val,by have := r.bound;have := (r.terminal i).isLt;omega⟩
  | inr (inl i) => ⟨2*(r.index i).val,by have := r.bound;have := (r.index i).isLt;omega⟩
  | inr (inr i) => ⟨2*(r.index i).val+1,by have := r.bound;have := (r.index i).isLt;omega⟩

def unpack (r : Board T I N) (u : Fin N) : Option (Axes T I) :=
  if h : u.val < 2*r.sizeI then
    let i := r.index.symm ⟨u.val / 2,by omega⟩
    some (inr (if u.val%2 = 0 then inl i else inr i))
  else if p : u.val < r.num then
    some (inl (r.terminal.symm ⟨u.val - 2*r.sizeI,by unfold num at p;omega⟩))
  else none

end Board

end Boarding

end
end FastLDMI.Blocking.Tree
