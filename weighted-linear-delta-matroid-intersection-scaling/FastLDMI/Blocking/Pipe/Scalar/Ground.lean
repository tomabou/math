import FastLDMI.Blocking.Pipe.Scalar.PaintOutput

/-! Start from the input table and the identity coefficient matrix. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}
    {Y : Sq K k} {mask₀ : Flags N}

open Arms.TF
open scoped Matrix
variable {E : Arms.TF.Engine (Fin N) K} {F : Book (Fin N) K m}
    {w : Fin N → K} {u : Fin N} {ys : List K}

def beginTable (A : Sq K N) : Result (Physical N K) :=
  let y := tabulate (Bound.given N) fun i =>
    tabulate (Bound.given N) fun j => Result.mk (A i j) (2*fetch1)
  let z := tabulate (Bound.given N) fun i =>
    tabulate (Bound.given N) fun j => Result.mk
      (if i=j then (1 : K) else 0) (test1+pass1)
  ⟨⟨⟨y.value,[]⟩,Matrix.of z.value⟩,2*callWith 2+y.cost+z.cost+pass1+2*produce 2⟩

theorem beginTable_eq (A : Sq K N) :
    beginTable A = ⟨⟨⟨A,[]⟩,1⟩,2*MM.loopCost N (MM.loopCost N 2)+21⟩ := by
  simp only [beginTable,MM.tabulate_uniform,Result.mk.injEq]
  constructor
  · rfl
  simp only [MM.loopCost,fetch1,pass1,callWith,sendArgs,fields,produce,returnArgs,store1,test1]
  ring

theorem beginTable_valid (A : Sq K N) : (beginTable A).value.Represents A ∧
    (∀ j, (beginTable A).value.Holds j (fun i => if i=j then 1 else 0)) ∧
    (beginTable A).value.table.pending.length = 0 := by
  rw [beginTable_eq]
  refine ⟨?_,fun _ _ => rfl,rfl⟩
  simp only [Represents,Matrix.mul_one]
  ext i j
  exact add_zero _

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
