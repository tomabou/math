import FastLDMI.Blocking.Pipe.RootClosed

/-! The original root name whose residual is tested shares the resulting proxy upon a confirmed failure. -/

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

def Argument.lender (q : Argument I X K) (k : I) := if q.y k = 0 then q.b else q.a

theorem Supplied.connect (v : Supplied A S L c φ s₀ q)
    (t : Persists (q.load s₀ e μ k).book p₀.next.book)
    (w : Verified A S L c okay s₀ q.x q.y c₀ p₀) :
    Verified A S L c okay s₀ q.x q.y c₀ (p₀.connect e (q.lender k)) := by
  have h : Names (q.load s₀ e μ k).book e (Lane.residue q.x q.y k) := new_name
  have d := t.names h
  unfold Argument.lender
  split
  · apply w.connect d (w.growth.names v.y)
    intro W n
    have r := w.correct
    rw [n] at r
    exact residual_other r.2
  apply w.connect d (w.growth.names v.x)
  intro W n
  have r := w.correct
  rw [n] at r
  exact residual r.2

end Memo
end
end FastLDMI.Blocking.Route.Pipe
