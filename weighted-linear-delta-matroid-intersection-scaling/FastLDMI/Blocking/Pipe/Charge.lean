import FastLDMI.Blocking.Pipe.Withdrawal

/-! Bookkeeping for a depth-first comparison including its endpoint activation. -/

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

theorem raw_limit (lv : U.card ≤ F.card)
    (groups : s₁.book.groups (insert e F) ≤ s₀.book.groups F + 1 ∧
      s₂.book.groups F ≤ b₀.groups (insert e F))
    (names : m s₂.child + W.card ≤ m s₀.child + V.card + Deck.fee tag ans)
    (acts : s₂.listed.card + Deck.anon tag ≤ s₀.listed.card + E.card)
    (visits : tr.splits + (b₀.groups (insert e F) + W.card) ≤
      (s₁.book.groups (insert e F) + V.card) + Deck.spare U ans)
    (spent : V.card + E.card + c.reserve s₂ F (response s₂.book a₁ ans) ≤
      (c.available s₀ F).card + W.card) :
    Limit c m s₀ F (Notice.out s₂ a₁ ans R tr) 1 := by
  obtain ⟨sg,eg⟩ := groups
  cases ans with
  | none =>
    change m s₂.child + W.card ≤ m s₀.child + V.card + Deck.anon tag at names
    change _ ≤ _ + 0 at visits
    change V.card + E.card + (c.available s₂ F).card ≤ _ at spent
    constructor
    · change m s₂.child + s₂.listed.card + (c.available s₂ F).card ≤
        m s₀.child + s₀.listed.card + (c.available s₀ F).card + 0
      omega
    · change tr.splits + ((c.available s₂ F).card + s₂.book.groups F) ≤
        ((c.available s₀ F).card + s₀.book.groups F) + 1 + 0
      omega
  | some p =>
    change m s₂.child + W.card ≤ m s₀.child + V.card + 1 at names
    change _ ≤ _ + U.card at visits
    change V.card + E.card + 0 ≤ _ at spent
    constructor
    · change m s₂.child + s₂.listed.card + 0 ≤
        m s₀.child + s₀.listed.card + (c.available s₀ F).card + 1
      omega
    · change tr.splits + 0 ≤
        ((c.available s₀ F).card + s₀.book.groups F) + 1 + F.card
      omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
