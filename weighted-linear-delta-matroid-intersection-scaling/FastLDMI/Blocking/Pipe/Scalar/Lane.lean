import FastLDMI.Blocking.Pipe.Scalar.Stride

/-! Index loops build one node per position. Static tabulation charges each write independently. -/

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

def alloc (n : ℕ) (a : Y) := tabulate (Bound.given n) (fun _ => Result.mk a pass1)

theorem alloc_eq (n : ℕ) (a : Y) :
    alloc n a = ⟨fun _ => a,3+n*4⟩ :=
  MM.tabulate_uniform (Bound.given n) (fun _ => a) pass1

def lane (n : ℕ) (up : Bool) : Result (List (Fin n)) :=
  ⟨if up then List.finRange n else (List.finRange n).reverse,
    test1+pass1+n*(test1+arith1+push1)+test1⟩

theorem lane_time (n : ℕ) (up : Bool) : (lane n up).cost = 3+n*5 := by
  simp only [lane];scalar_charges

theorem upward {step : Fin n → Y → Result Y} {inv : Finset (Fin n) → Y → Prop}
    (h : ∀ i s y, (∀ j ∈ s, j < i) → inv s y → inv (insert i s) (step i y).value)
    (y : Y) (m : inv ∅ y) : inv univ (stride step (lane n true).value y).value := by
  have t := stride_ok (r:=(· < ·)) (inv:=inv) (step:=step) h
      _ (increasing n) (by simp) _ m
  rw [positions,empty_union] at t
  exact t

theorem downward {step : Fin n → Y → Result Y} {inv : Finset (Fin n) → Y → Prop}
    (h : ∀ i s y, (∀ j ∈ s, i < j) → inv s y → inv (insert i s) (step i y).value)
    (y : Y) (m : inv ∅ y) : inv univ (stride step (lane n false).value y).value := by
  have t := stride_ok (r:=(· > ·)) (inv:=inv) (step:=step) h
      _ (decreasing n) (by simp) _ m
  rw [List.toFinset_reverse,positions,empty_union] at t
  exact t

theorem lane_length (n : ℕ) (u : Bool) : (lane n u).value.length = n := by
  cases u <;> simp [lane]

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
