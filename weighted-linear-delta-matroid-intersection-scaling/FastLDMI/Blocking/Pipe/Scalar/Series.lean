import FastLDMI.Blocking.Pipe.Scalar.Chunk

/-! Run a specified operation on consecutive batches. The cost guard is derived from recursion on the number of remaining items. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

def series (b : ℕ) (f : List V → Result (List W)) : ℕ → List V → Result (List W)
  | 0,_ => ⟨[],test1+produce 1⟩
  | _+1,[] => ⟨[],2*test1+produce 1⟩
  | n+1,x::xs =>
    let a := front b (x::xs)
    let t := f a.value.1
    let r := series b f n a.value.2
    let z := concat t.value r.value
    ⟨z.value,2*test1+callWith 2+a.cost+fields 2+callWith 1+t.cost+
      arith1+callWith 4+r.cost+callWith 2+z.cost+produce 1⟩

def batches (b : ℕ) (f : List V → Result (List W)) (xs : List V) :=
  let u := lengthRun xs
  let t := series b f u.value xs
  Result.mk t.value (callWith 1+u.cost+callWith 4+t.cost+produce 1)

variable {f : List V → Result (List W)} {mapCell : V → W}

structure BlockRule (b p : ℕ) (f : List V → Result (List W)) (mapCell : V → W) : Prop where
  positive : 0 < b
  enough : b ≤ p
  value : ∀ xs, xs.length ≤ b → (f xs).value = xs.map mapCell
  cost : ∀ xs, xs.length ≤ b → (f xs).cost ≤ p

theorem series_value (h : BlockRule b n f mapCell) (a : List V) (m : ℕ) (e : a.length ≤ m) :
    (series b f m a).value = a.map mapCell := by
  induction m generalizing a with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),series]
  | succ m ih =>
    cases a with
    | nil => simp [series]
    | cons x xs =>
      let l := x::xs
      have v : (l.drop b).length ≤ m := by
        rw [List.length_drop];unfold l
        have := h.positive;omega
      have t := h.value (l.take b) (List.length_take_le ..)
      simp only [series,front_value,concat_value]
      rw [ih _ v,t,← List.map_append,List.take_append_drop]

@[simp] theorem series_nil (b m : ℕ) (f : List V → Result (List W)) :
    (series b f m []).cost ≤ 5 := by
  cases m <;> simp only [series] <;> scalar_charges

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
