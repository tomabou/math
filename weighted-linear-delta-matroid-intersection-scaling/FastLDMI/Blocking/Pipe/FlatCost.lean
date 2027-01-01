import FastLDMI.Blocking.Pipe.ResidualCost

/-! The chosen orientation of a rank-one comparison preserves both credit estimates. -/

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

theorem FlatRun.limit (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (u : Ready A S L c okay s₀) (t : FlatRun c L step s₀ a₁ a₂ s₁ ans R tr)
    (l : a₁ ∈ F) (r : a₂ ∈ F) (rich : Rich c φ s₀ F R) (p : Clean c s₀ a₁ a₂)
    (na : Names s₀.book a₁ x) (nb : Names s₀.book a₂ y) (f : Flat c.H x y) :
    Limit c m s₀ F (Notice.out s₁ a₃ ans R tr) 1 := by
  rw [←na.2,←nb.2] at f
  unfold FlatRun at t
  split at t
  · next e => exact t.limit g meter h u r l rich p.swap f.symm (.inr e)
  next e => exact t.limit g meter h u l r rich p f (.inl e)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
