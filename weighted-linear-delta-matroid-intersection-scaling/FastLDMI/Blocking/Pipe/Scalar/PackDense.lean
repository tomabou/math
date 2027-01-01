import FastLDMI.Blocking.Pipe.Scalar.Recovery

/-! A linked list becomes a dense lookup array by a length pass followed by writes from the right end of the allocation. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

def pushFront {V : Type} : (xs : List V) → Result (Fin xs.length → V)
  | [] => ⟨Fin.elim0,test1+produce 1⟩
  | x::xs =>
    let q := pushFront xs
    ⟨Fin.cons x q.value,readNode 2+callWith 2+q.cost+arith1+store1+produce 1⟩

theorem pushFront_value (xs : List V) : (pushFront xs).value = xs.get := by
  induction xs with
  | nil => funext i;exact Fin.elim0 i
  | cons x xs ih =>
    funext i
    rw [pushFront]
    dsimp only
    rw [ih]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    rfl

theorem pushFront_cost (xs : List V) : (pushFront xs).cost ≤ 18*xs.length+4 := by
  induction xs with
  | nil => simp only [pushFront];scalar_charges
  | cons x xs ih => simp only [pushFront,List.length_cons];scalar_charges

def pack (xs : List V) :=
  let n := lengthRun xs
  let a := pushFront xs
  Result.mk a.value (callWith 1+n.cost+1+arith1+callWith 2+a.cost+produce 2)

@[simp] theorem pack_value (xs : List V) : (pack xs).value = xs.get := pushFront_value _

theorem pack_cost (xs : List V) : (pack xs).cost ≤ 40*(xs.length+1) := by
  have h := pushFront_cost xs
  have k := length_time xs
  simp only [pack]
  scalar_charges

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
