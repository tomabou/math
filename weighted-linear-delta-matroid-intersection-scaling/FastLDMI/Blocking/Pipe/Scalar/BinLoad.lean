import FastLDMI.Blocking.Pipe.Scalar.PointerAccount

/-! Build the registration lists by one index pass. Each item is placed in the bucket matching its cursor. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}


namespace Pointer
variable {A : Table n K} {loc : Fin n → Bool}
    {jobs : Finset (Fin n)} {p p' : CursorMap n} {q q' : Bins n}
    {width : ℕ} {xs ys : List (Fin n)}

def init (n k : ℕ) :=
  let a := tabulate (Bound.given (k+1)) fun _ => Result.mk ([] : List (Fin n)) fetch1
  let y : Bins n := fun i => if h : i < k+1 then a.value ⟨i,h⟩ else []
  Result.mk y (arith1+callWith 1+a.cost+produce 1)

@[simp] theorem init_value (n k : ℕ) : (init n k).value = (fun _ => []) := by
  funext i;simp [init,MM.tabulate_uniform]

theorem init_cost (n k : ℕ) : (init n k).cost ≤ 20*(k+1) := by
  simp only [init,MM.tabulate_uniform,MM.loopCost];scalar_charges

def load (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) (z : Bins n) :
    List (Fin n) → Result (Bins n)
  | [] => ⟨z,test1+produce 1⟩
  | i::is =>
    let t := load jobs p k z is
    let c := readNode 2+callWith 5+t.cost+2*fetch1+3*test1+2*arith1+produce 1
    if i ∈ jobs ∧ 0 < p i ∧ p i ≤ k then
      ⟨Function.update t.value (p i) (i::t.value (p i)),c+fetch1+push1+store1⟩
    else ⟨t.value,c⟩

theorem load_cost (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) (z : Bins n)
    (xs : List (Fin n)) : (load jobs p k z xs).cost ≤ 36*(xs.length+1) := by
  induction xs with
  | nil => simp only [load];scalar_charges
  | cons i is ih =>
    simp only [load,List.length_cons]
    split <;> scalar_charges

theorem load_value (jobs : Finset (Fin n)) (p : CursorMap n) (xs : List (Fin n))
    {a k : ℕ} (e : 0 < a) (q : a ≤ k) :
    (load jobs p k (fun _ => []) xs).value a =
      xs.filter (fun i => decide (i ∈ jobs ∧ p i = a)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [load,Function.update_apply,List.filter_cons]
    split
    next h =>
      simp only [Function.update_apply,decide_eq_true_eq]
      split
      next r => subst a;rw [ih,if_pos ⟨h.1,rfl⟩]
      next r => rw [ih,if_neg (fun k => r k.2.symm)]
    next h =>
      simp only [decide_eq_true_eq]
      rw [ih,if_neg]
      rintro ⟨u,r⟩
      exact h ⟨u,r.symm ▸ e,r.symm ▸ q⟩

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
