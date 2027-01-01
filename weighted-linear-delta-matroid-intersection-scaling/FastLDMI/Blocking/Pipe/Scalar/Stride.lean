import FastLDMI.Blocking.Pipe.Scalar.RefundCorrect

/-! Uniform primitive iteration over a slab, either in increasing order or in decreasing order. The induction principle tracks the processed vertices. -/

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

def stride (step : Fin n → Y → Result Y) : List (Fin n) → Y → Result Y
  | [],y => ⟨y,test1+produce 1⟩
  | i::is,y =>
    let a := step i y
    let v := stride step is a.value
    ⟨v.value,readNode 2+callWith 2+a.cost+callWith 3+v.cost+produce 1⟩

theorem stride_ok {r : Fin n → Fin n → Prop} {step : Fin n → Y → Result Y}
    {inv : Finset (Fin n) → Y → Prop} 
    (h : ∀ i s y, (∀ j ∈ s, r j i) → inv s y → inv (insert i s) (step i y).value)
    (xs : List (Fin n)) (a : xs.Pairwise r) (g : ∀ j ∈ S, ∀ i ∈ xs, r j i)
    (y : Y) (m : inv S y) : inv (S ∪ xs.toFinset) (stride step xs y).value := by
  induction xs generalizing S y with
  | nil => simpa [stride]
  | cons i xs ih =>
    obtain ⟨e,l⟩ := List.pairwise_cons.mp a
    have t : S ∪ (i::xs).toFinset = insert i S ∪ xs.toFinset := by ext;simp
    rw [t]
    refine ih l ?_ _ (h i S y (fun _ q => g _ q _ (by simp)) m)
    intro j k u v
    rcases mem_insert.mp k with rfl|j
    · exact e _ v
    exact g _ j _ (List.mem_cons_of_mem _ v)

theorem stride_time {step : Fin n → Y → Result Y} (h : ∀ i y, (step i y).cost ≤ m)
    (xs : List (Fin n)) (y : Y) : (stride step xs y).cost ≤ (m+24)*xs.length+5 := by
  induction xs generalizing y with
  | nil => simp only [stride];scalar_charges
  | cons i xs ih =>
    have e := ih (step i y).value
    have t := h i y
    simp only [stride,List.length_cons,Nat.mul_add,mul_one]
    scalar_charges

theorem positions (n : ℕ) : (List.finRange n).toFinset = univ := by ext;simp

theorem increasing (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  have t := RestorePlan.numeric_sorted n
  rw [RestorePlan.SortedRows,RestorePlan.highToLow,List.pairwise_reverse] at t
  exact t

theorem decreasing (n : ℕ) : (List.finRange n).reverse.Pairwise (· > ·) := 
  RestorePlan.numeric_sorted n

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
