import FastLDMI.Blocking.Pipe.Apply

/-! Dispatch a potentially nonzero numerical name against a standing prefix proxy. Failure commits the two names to a common group. -/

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

structure Outcome (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (s t : Tape X I K Y) (a e : X) (x y : I → K)
    (p : Option (Plan I K)) (R : Finset I) (n : ℕ) : Prop where
  post : Ready A S L c okay t
  growth : Stage s t n
  result : Settles A S L t.book a e x y R p
  roof : Roof L c.H x y R

theorem Outcome.swap (p : Outcome A S L c okay s₀ s₁ a₁ a₂ x y ans R c₀) :
    Outcome A S L c okay s₀ s₁ a₂ a₁ y x ans R c₀ :=
  ⟨p.post,p.growth,p.result.swap,p.roof.swap⟩

theorem Outcome.widen (p : Outcome A S L c okay s₀ s₁ a₁ a₂ x y ans R c₀)
    (q : c₀ ≤ c₁) : Outcome A S L c okay s₀ s₁ a₁ a₂ x y ans R c₁ :=
  ⟨p.post,p.growth.inc q,p.result,p.roof⟩

def Tape.after (s : Tape X I K Y) (a e : X) : Option (Plan I K) → Tape X I K Y
  | some _ => s
  | none => s.attach a e (s.book.hold e)

inductive Submit (c : Machine I X) (L : Finset I) (step : Deck.Child X Y I K)
    (s : Tape X I K Y) (tag : Option X) (a e : X) :
    Tape X I K Y → Option (Plan I K) → Finset I → Lane.Tree I → Prop
  | run {b y p R t} :
      Deck.Walk (c.deck s e) L step s.book s.child tag (s.book.val a) b y p R t →
      Submit c L step s tag a e ((s.transfer b y).after a e p) p R t

theorem submit (g : Deck.Good A S L c.H okay step) (u : Ready A S L c okay s₀)
    (n : a₂ ∈ s₀.listed) (tag : Option X) (a : X) :
    ∃ t p R tr, Submit c L step s₀ tag a a₂ t p R tr := by
  obtain ⟨b,y,p,R,t,w⟩ := Deck.walk g (u.deck n) u.good tag (s₀.book.val a)
  exact ⟨_,_,_,_,.run w⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
