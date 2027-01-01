import FastLDMI.Blocking.Pipe.Scalar.Refund

/-! One reverse transfer. The parent's outstanding obligation decreases by the child's available residual up to the amount needed. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

def release (l : Links n) (f : CursorMap n) (r : Refund n) (i : Fin n) :=
  match l i with
  | none => r.need
  | some j => Function.update r.need j (r.need j - nextTake l f r i)

def transfer (l : Links n) (h p f : CursorMap n) (r : Refund n) (i : Fin n) : Result (Refund n) :=
  let x := nextTake l f r i
  let a := release l f r i
  let b := p i + x
  let t := Refund.mk (Function.update a i (b-h i)) (Function.update r.moved i x)
    (Function.update r.left i (h i-b))
  let c := fields 3+fetch1+test1+(if (l i).isSome then 3*fetch1+test1+arith1+store1 else pass1)+
    2*fetch1+3*arith1+3*store1+produce 3
  ⟨t,c⟩

theorem transfer_time (l : Links n) (h p f : CursorMap n) (r : Refund n) (i : Fin n) :
    (transfer l h p f r i).cost ≤ 40 := by
  simp only [transfer];split <;> scalar_charges

theorem next_le : nextTake links f r₀ u ≤ f u := by
  unfold nextTake;split
  · exact Nat.zero_le _
  exact min_le_right ..

theorem next_null (a : links u = none) : nextTake links f r₀ u = 0 := by simp [nextTake,a]

theorem release_eq (j : Fin n) :
    release links f r₀ u j = r₀.need j - edge links f u j ∧
    release links f r₀ u j + edge links (Function.update r₀.moved u (nextTake links f r₀ u)) u j =
      r₀.need j := by
  cases e : links u with
  | none => simp [release,e,edge]
  | some v =>
    by_cases y : j = v
    · subst v
      rcases le_total (r₀.need j) (f u) with a|a
      · simp [release,nextTake,e,edge,min_eq_left a,Nat.sub_eq_zero_of_le a]
      simp [release,nextTake,e,edge,min_eq_right a,Nat.sub_add_cancel a]
    simp [release,nextTake,e,edge,Function.update_apply,y,Ne.symm y]

theorem flow_head (d : u ∉ S) (v : Fin n) (k : ℕ) :
    flow links (Function.update f u k) (insert u S) v =
    flow links f S v + edge links (Function.update f u k) u v := by
  rw [flow_insert d]
  refine congrArg (· + _) (sum_congr rfl ?_)
  intro i m
  have e : i ≠ u := by rintro rfl;exact d m
  simp [edge,e]

theorem flow_early (l : earlier links) (a : ∀ j ∈ S, j < u) :
    flow links f (insert u S) u = 0 := by
  apply sum_eq_zero
  intro i m
  have b : i ≤ u := (mem_insert.mp m).elim (fun e => e.le) (fun y => (a _ y).le)
  exact if_neg (fun r => (l _ _ r).not_ge b)

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
