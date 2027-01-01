import FastLDMI.Blocking.Pipe.BorrowCount

/-! On a verified failure the temporary ticket can be transferred back to the original name. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}
omit [Fintype I]

theorem Limit.reclaim (u : Ready A S L c okay s₀)
    (v : Stage s₀ s₁ n₀) (same : s₁.demand m = s₀.demand m)
    (l : F ⊆ s₀.book.used) (a : a₁ ∈ F) (n : e ∉ s₀.book.used)
    (p : c.proxy s₀ a₁ = none) (r : Limit c m s₁ (loan F a₁ e) p₀ n₁)
    (z : ∀ W, p₀.reply = .loss W → p₀.next.book.key e = p₀.next.book.key a₁) :
    Limit c m s₀ F p₀ (n₁ + 1) := by
  have h : e ∉ F := fun t => n (l t)
  have q : c.credit m s₁ (loan F a₁ e) ≤ c.credit m s₀ F :=
    Nat.add_le_add same.le (borrow_free u v l a p)
  have k := borrow_fuel (e:=e) u v l a p
  have b : c.fuel s₁ (loan F a₁ e) + n₁ ≤ c.fuel s₀ F + (n₁ + 1) := by omega
  obtain ⟨x,y⟩ := r
  cases t : p₀.reply with
  | win π =>
    rw [t] at x y
    rw [loan_width a h] at y
    constructor
    · rw [t]
      exact x.trans (Nat.add_le_add q le_rfl)
    rw [t]
    exact y.trans (Nat.add_le_add b le_rfl)
  | loss W =>
    have f := return_free (c:=c) a h (z _ t)
    have w := Nat.add_le_add f (return_groups (F:=F) (z _ t))
    rw [t] at x y
    constructor
    · rw [t]
      exact (Nat.add_le_add le_rfl f).trans (x.trans (Nat.add_le_add q le_rfl))
    rw [t]
    exact (Nat.add_le_add le_rfl w).trans (y.trans (Nat.add_le_add b le_rfl))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
