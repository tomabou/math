import FastLDMI.Blocking.Pipe.Relay

/-! Entry decision made before any opponent coordinates are erased. -/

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

def Clean (c : Machine I X) (s : Tape X I K Y) (a b : X) :=
  s.book.key a ≠ s.book.key b ∧ c.proxy s a = none ∧ c.proxy s b = none

inductive Bypass (c : Machine I X) (L : Finset I) (step : Deck.Child X Y I K)
    (s : Tape X I K Y) (a b : X) :
    Tape X I K Y → Option (Plan I K) → Finset I → Lane.Tree I → Prop
  | same : s.book.key a = s.book.key b → Bypass c L step s a b s none ∅ .leaf
  | right {u p R t} : s.book.key a ≠ s.book.key b →
      Relay c L step s a b u p R t → Bypass c L step s a b u p R t
  | left {u p R t} : s.book.key a ≠ s.book.key b → c.proxy s b = none →
      Relay c L step s b a u p R t → Bypass c L step s a b u p R t

theorem entry (g : Deck.Good A S L c.H okay step) (u : Ready A S L c okay s₀)
    (l : a₁ ∈ s₀.book.used) (r : a₂ ∈ s₀.book.used) :
    Clean c s₀ a₁ a₂ ∨ ∃ t p R tr, Bypass c L step s₀ a₁ a₂ t p R tr := by
  by_cases e : s₀.book.key a₁ = s₀.book.key a₂
  · exact .inr ⟨_,_,_,_,.same e⟩
  by_cases y : c.proxy s₀ a₂ = none
  · by_cases x : c.proxy s₀ a₁ = none
    · exact .inl ⟨e,x,y⟩
    obtain ⟨_,_,_,_,j⟩ := relay g u l x a₂
    exact .inr ⟨_,_,_,_,.left e y j⟩
  obtain ⟨_,_,_,_,j⟩ := relay g u r y a₁
  exact .inr ⟨_,_,_,_,.right e j⟩

theorem Bypass.valid (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (p : Bypass c L step s₀ a₁ a₂ s₁ ans R tr) :
    Outcome A S L c okay s₀ s₁ a₁ a₂ x y ans R 0 := by
  cases p with
  | same e => exact ⟨u,.refl,⟨e,empty_subset _⟩,Roof.empty⟩
  | right _ v => exact v.valid g u l r
  | left _ _ v => exact (v.valid g u r l).swap

omit [Fintype I] in
theorem Bypass.not_clean (p : Bypass c L step s₀ a₁ a₂ s₁ ans R tr) :
    ¬Clean c s₀ a₁ a₂ := by
  rintro ⟨e,x,y⟩
  cases p with
  | same m => exact e m
  | right _ v => cases v with | run n => exact n y
  | left _ _ v => cases v with | run n => exact n x

end Memo
end
end FastLDMI.Blocking.Route.Pipe
