import FastLDMI.Blocking.Pipe.Settle

/-! A rank-one leaf chooses the endpoint to be scanned before allocating the standing residual name. -/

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

def FlatRun (c : Machine I X) (L : Finset I) (step : Deck.Child X Y I K)
    (s : Tape X I K Y) (a b : X) :=
  if spot c.row c.H (s.book.val a) = none
  then Prepare c L step s b a else Prepare c L step s a b

theorem flat (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀)
    (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (f : Flat c.H x y) (m : 0 < s₀.spare.length) :
    ∃ t p R tr, FlatRun c L step s₀ a₁ a₂ t p R tr := by
  unfold FlatRun
  rw [l.2]
  by_cases e : spot c.row c.H x = none
  · rw [if_pos e];exact prepare g u r l f.symm (.inr e) m
  rw [if_neg e];exact prepare g u l r f (.inl e) m

theorem FlatRun.valid (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀)
    (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (f : Flat c.H x y) (p : FlatRun c L step s₀ a₁ a₂ s₁ ans R tr) :
    Outcome A S L c okay s₀ s₁ a₁ a₂ x y ans R 1 := by
  unfold FlatRun at p
  rw [l.2] at p
  split at p
  · next e => exact (p.valid g u r l f.symm (.inr e)).swap
  next e => exact p.valid g u l r f (.inl e)

omit [Fintype I] in
theorem FlatRun.unique (u : Deck.Unique step) {ans' : Option (Plan I K)} {tr' : Lane.Tree I}
    (p : FlatRun c L step s₀ a₁ a₂ s₁ ans R tr)
    (q : FlatRun c L step s₀ a₁ a₂ s₂ ans' V tr') :
    s₁ = s₂ ∧ ans = ans' ∧ R = V ∧ tr = tr' := by
  unfold FlatRun at p q
  split at p <;> rename_i h
  · rw [if_pos h] at q
    exact p.unique u q
  rw [if_neg h] at q
  exact p.unique u q

end Memo
end
end FastLDMI.Blocking.Route.Pipe
