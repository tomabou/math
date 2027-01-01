import FastLDMI.Blocking.Pipe.Series.RoundsBill

/-! Converting lists of positions to membership arrays and filtering active rows. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

def writeSet : List (Fin N) → Result (Finset (Fin N))
  | [] =>
    let x := Activation.alloc N false
    ⟨MM.Schur.mask x.value,readNode 0+callWith 2+x.cost+produce 1⟩
  | i::is =>
    let v := writeSet is
    ⟨insert i v.value,readNode 2+callWith 1+v.cost+pass1+store1+produce 1⟩

theorem writeSet_value (is : List (Fin N)) : (writeSet is).value = is.toFinset := by
  induction is with
  | nil => simp [writeSet,Activation.alloc_eq,MM.Schur.mask]
  | cons i is ih => simp [writeSet,ih]

theorem writeSet_time (is : List (Fin N)) : (writeSet is).cost ≤ 16*is.length+4*N+15 := by
  induction is with
  | nil => simp only [writeSet,Activation.alloc_eq,List.length_nil];scalar_charges
  | cons i is ih =>
    simp only [writeSet,List.length_cons]
    scalar_charges

def subtract (T U : Finset (Fin N)) :=
  let v := tabulate (Bound.given N) fun i =>
    Result.mk (decide (i ∈ T ∧ i ∉ U)) (2*fetch1+2*test1+arith1+produce 1)
  Result.mk (MM.Schur.mask v.value) (callWith 2+v.cost+produce 1)

theorem subtract_eq (T U : Finset (Fin N)) : subtract T U = ⟨T \ U,11*N+11⟩ := by
  simp only [subtract,MM.tabulate_uniform,MM.loopCost,Result.mk.injEq]
  refine ⟨?_,by scalar_charges⟩
  ext;simp [MM.Schur.mask]

def flags (S : Finset (Fin N)) :=
  tabulate (Bound.given N) fun i => Result.mk (decide (i ∈ S)) (fetch1+produce 1)

theorem flags_value (S : Finset (Fin N)) : MM.Schur.mask (flags S).value = S := by
  ext;simp [flags,MM.tabulate_uniform,MM.Schur.mask]

theorem flags_time (S : Finset (Fin N)) : (flags S).cost = 7*N+3 := by
  simp only [flags,MM.tabulate_uniform,MM.loopCost];scalar_charges

end
end FastLDMI.Blocking.Tree
