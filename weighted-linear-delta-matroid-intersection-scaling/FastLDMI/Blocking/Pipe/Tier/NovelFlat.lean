import FastLDMI.Blocking.Pipe.Tier.NovelExpense

/-! Root comparison cost for leaf and bypass cases. -/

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

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
open Conveyor

theorem flat_budget
    (g : Deck.Good A S L c.H ok (logged sink))
    (u : Ready A S L c ok s₀)
    (l : Names s₀.book a₁ x) (t : Names s₀.book a₂ y)
    (z : Flat c.H x y)
    (v : FlatRun c L (logged sink) s₀ a₁ a₂ s₁ none R tr)
    (f : r.L = L \ c.H)
    (a : Required c O R) (b : O ⊆ s₀.book.used)
    (h : c.available s₀ O ⊆ c.available s₁ O) :
    expense r s₁ + flatFee c s₀ a₁ a₂ ≤ expense r s₀ + 1 := by
  unfold flatFee
  unfold FlatRun at v
  split at v
  · next m =>
    rw [if_pos m]
    rw [l.2] at m
    exact anchor_budget g u t l z.symm (.inr m) v f a b h
  next m =>
    rw [if_neg m]
    rw [l.2] at m
    exact anchor_budget g u l t z (.inl m) v f a b h

theorem relay_budget
    (u : Ready A S L c ok s₀) (l : a₂ ∈ s₀.book.used)
    (v : Relay c L (logged sink) s₀ a₁ a₂ s₁ ans R tr) :
    expense r s₁ ≤ expense r s₀ := by
  cases v with
  | run z p => exact no_anchor p (u.listed l z)

theorem bypass_budget
    (u : Ready A S L c ok s₀)
    (l : a₁ ∈ s₀.book.used) (t : a₂ ∈ s₀.book.used)
    (v : Bypass c L (logged sink) s₀ a₁ a₂ s₁ ans R tr) :
    expense r s₁ ≤ expense r s₀ := by
  cases v with
  | same => exact le_rfl
  | right _ p => exact relay_budget u t p
  | left _ _ p => exact relay_budget u l p

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

