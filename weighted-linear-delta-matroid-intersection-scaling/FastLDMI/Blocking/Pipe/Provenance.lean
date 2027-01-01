import FastLDMI.Blocking.Pipe.ReceiveBound

/-! Causal order of requests to the earlier service. Activity stops at its first win and all forwarded charges are recorded. -/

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

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}
omit [Fintype I]

inductive Trail (step : Deck.Child X Y I K) :
    Y → Y → Finset I → Bool → Prop where
  | stay {s} : Trail step s s ∅ false
  | one {s t a x y v q R} : step s t a x y v q R → Trail step s v R (wins q)
  | more {s t u R V w} : Trail step s t R false → Trail step t u V w →
      Trail step s u (R ∪ V) w
  | pad {s t R V w} : Trail step s t R w → R ⊆ V → Trail step s t V w

theorem Deck.Walk.trail
    (p : Deck.Walk δ L step b₀ y₀ tag x b₁ y₁ ans R tr) :
    Trail step y₀ y₁ R ans.isSome := by
  induction p with
  | @done _ _ _ _ _ q _ _ s =>
    have y := Trail.one s
    cases q <;> exact y
  | win _ _ ih => exact ih.pad (subset_insert ..)
  | loss _ _ _ ih jh => exact (ih.more jh).pad (subset_insert ..)

theorem Submit.trail (p : Submit c L step s₀ tag a₁ e s₁ ans R tr) :
    Trail step s₀.child s₁.child R ans.isSome := by
  cases p with
  | run w => cases ans <;> exact w.trail

theorem Relay.trail (p : Relay c L step s₀ a₁ a₂ s₁ ans R tr) :
    Trail step s₀.child s₁.child R ans.isSome := by
  cases p with
  | @run q _ _ _ w => cases q <;> exact w.trail

theorem Bypass.trail (p : Bypass c L step s₀ a₁ a₂ s₁ ans R tr) :
    Trail step s₀.child s₁.child R ans.isSome := by
  cases p with
  | same => exact .stay
  | right _ w => exact w.trail
  | left _ _ w => exact w.trail

theorem FlatRun.trail (p : FlatRun c L step s₀ a₁ a₂ s₁ ans R tr) :
    Trail step s₀.child s₁.child R ans.isSome := by
  have f {a b : X} (w : Prepare c L step s₀ a b s₁ ans R tr) :
      Trail step s₀.child s₁.child R ans.isSome := by
    cases w with
    | stop => exact .stay
    | lift _ _ t =>
      have z := t.trail
      rw [Machine.loaded.2] at z
      cases ans <;> exact z
  unfold FlatRun at p
  split at p <;> exact f p

end Memo
end
end FastLDMI.Blocking.Route.Pipe
