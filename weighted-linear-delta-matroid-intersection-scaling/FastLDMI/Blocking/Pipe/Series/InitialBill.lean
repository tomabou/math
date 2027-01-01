import FastLDMI.Blocking.Pipe.Series.Initial

/-! The initial dense diagonal store and all cursor pages have quadratic total initialization time. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

theorem beginning_time (h : Curve.Balanced d) (S : SetOf d) :
    (beginState K S).cost ≤ 250*(d.capacity*d.capacity) := by
  have l := standard h
  have a := (Nat.le_mul_of_pos_left _ l.positive).trans l.covers.le
  have p := positive_capacity h
  have q := Nat.le_mul_of_pos_left d.capacity p
  have u := Wall.blank_time K p l
  simp only [beginState,Screen.emptyPages_eq,subtract_eq,
    MM.tabulate_uniform (Bound.given d.capacity) (fun i => i),MM.loopCost,callWith,sendArgs,
    fields,fetch1,pass1,produce,returnArgs,store1]
  have e := l.covers
  ring_nf at e u q ⊢
  omega

def meet (T U : Finset (Fin N)) :=
  let v := tabulate (Bound.given N) fun i =>
    Result.mk (decide (i ∈ T ∧ i ∈ U)) (2*fetch1+2*test1+arith1+produce 1)
  Result.mk (MM.Schur.mask v.value) (callWith 2+v.cost+produce 1)

theorem meet_eq (T U : Finset (Fin N)) : meet T U = ⟨T ∩ U,11*N+11⟩ := by
  simp only [meet,MM.tabulate_uniform,MM.loopCost,Result.mk.injEq]
  refine ⟨?_,by scalar_charges⟩
  ext;simp [MM.Schur.mask]

end Archive

end
end FastLDMI.Blocking.Tree
