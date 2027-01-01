import FastLDMI.Blocking.Pipe.Bypass

/-! Dispatch through known names is deterministic, including the carried lower state. -/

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
variable [DecidableEq K]
omit [Fintype I]

variable {ans' : Option (Plan I K)} {tr' : Lane.Tree I}

theorem Relay.ready (p : Relay c L step s₀ a₁ a₂ s₁ ans R tr) :
    c.proxy s₀ a₂ ≠ none := by
  cases p with
  | run n => exact n

theorem Relay.unique (u : Deck.Unique step)
    (p : Relay c L step s₀ a₁ a₂ s₁ ans R tr)
    (q : Relay c L step s₀ a₁ a₂ s₂ ans' V tr') :
    s₁ = s₂ ∧ ans = ans' ∧ R = V ∧ tr = tr' := by
  cases p with
  | run _ w =>
    cases q with
    | run _ z =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := w.unique u z
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem Bypass.unique (u : Deck.Unique step)
    (p : Bypass c L step s₀ a₁ a₂ s₁ ans R tr)
    (q : Bypass c L step s₀ a₁ a₂ s₂ ans' V tr') :
    s₁ = s₂ ∧ ans = ans' ∧ R = V ∧ tr = tr' := by
  cases p with
  | same m =>
    cases q with
    | same => exact ⟨rfl,rfl,rfl,rfl⟩
    | left n | right n => exact (n m).elim
  | right n v =>
    cases q with
    | same m => exact (n m).elim
    | right _ b => exact v.unique u b
    | left _ e => exact (v.ready e).elim
  | left n e v =>
    cases q with
    | same m => exact (n m).elim
    | right _ b => exact (b.ready e).elim
    | left _ _ b => exact v.unique u b

end Memo
end
end FastLDMI.Blocking.Route.Pipe
