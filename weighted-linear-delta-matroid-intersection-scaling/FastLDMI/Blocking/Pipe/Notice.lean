import FastLDMI.Blocking.Pipe.Flat

/-! A replay notice keeps the new state, the actual reply, the set of charged rows and the number of internal DFS splits together. -/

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

structure Notice (X I K Y : Type) where
  next : Tape X I K Y
  reply : Reply I K
  paid : Finset I
  visits : ℕ

variable {p₁ p₂ : Notice X I K Y}

structure Verified (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (s : Tape X I K Y) (x y : I → K)
    (n : ℕ) (p : Notice X I K Y) : Prop where
  post : Ready A S L c okay p.next
  growth : Stage s p.next n
  correct : Correct A S L x y p.paid p.reply
  roof : Roof L c.H x y p.paid

structure Report (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (s : Tape X I K Y) (a b : X) (x y : I → K)
    (U : Finset I) (n : ℕ) (p : Notice X I K Y) : Prop
    extends Verified A S L c okay s x y n p where
  includes : ∀ W, p.reply = .loss W → U ⊆ W
  paired : ∀ W, p.reply = .loss W → p.next.book.key a = p.next.book.key b

theorem Report.receipt (w : Report A S L c okay s₀ a₁ a₂ x y U c₀ p₁) :
    Receipt A S L x y p₁.paid U p₁.reply := ⟨w.correct,w.includes⟩

theorem Verified.inc (w : Verified A S L c okay s₀ x y c₀ p₁) (h : c₀ ≤ c₁) :
    Verified A S L c okay s₀ x y c₁ p₁ :=
  ⟨w.post,w.growth.inc h,w.correct,w.roof⟩

theorem Verified.prior (v : Stage s₀ s₁ c₀) (w : Verified A S L c okay s₁ x y c₁ p₁) :
    Verified A S L c okay s₀ x y (c₀+c₁) p₁ :=
  ⟨w.post,v.chain w.growth,w.correct,w.roof⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
