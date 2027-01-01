import FastLDMI.Blocking.Pipe.Load

/-! Transport the first actual reply from the ordinary representative to the exact pivot row. The request's original ordering may have been reversed. -/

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

def initialJob (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (φ ψ : I → I) (s : Tape X I K Y) (j : Job I X K) (k : I) (t : Lane.Tree I) :=
  j.first A (L \ S) c φ ψ s k t

def Opened (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (φ ψ : I → I) (s : Tape X I K Y) (j : Job I X K)
    (k : I) (t : Lane.Tree I) (p : Notice X I K Y) :=
  Issued A S L c okay φ (j.load A s k) (initialJob A S L c φ ψ s j k t) p

theorem Opened.actual (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (a : Parts A (L \ S) c φ j₀.lane k t₁ t₂)
    (p : Opened A S L c okay φ ψ s₀ j₀ k t₁ p₁) :
    Correct A S L (A k) (Lane.residue j₀.lane.screen (A j₀.lane.j) k) p₁.paid
      (target L (fiber (L \ S) ψ k) (A k) p₁.reply) := by
  have r := Report.receipt p
  exact Lane.ordinary_view u.guide ctx.scheme ctx.truth ctx.shadow
    (ctx.scheme.later a.split.last.1) (a.contact ctx.scheme)
    (Lane.first_view (b₀:=j₀.lane) r)

theorem Opened.loss (u : Ready A S L c okay s₀) (ctx : Context A S L c φ ψ)
    (a : Parts A (L \ S) c φ j₀.lane k t₁ t₂)
    (p : Opened A S L c okay φ ψ s₀ j₀ k t₁ p₁)
    (e : p₁.reply = .loss W) :
    Correct A S L (A k) (Lane.residue j₀.lane.screen (A j₀.lane.j) k) p₁.paid (.loss W) ∧
      firstSet A (L \ S) φ j₀.lane k t₁ ⊆ W := by
  have r := p.actual u ctx a
  rw [e] at r
  exact ⟨r,Report.includes p _ e⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
