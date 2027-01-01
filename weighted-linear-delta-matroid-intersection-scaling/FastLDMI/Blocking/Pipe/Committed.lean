import FastLDMI.Blocking.Pipe.Submit

/-! Total dispatch has a unique result. A returned failure retains the masks of both submitted names. -/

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

theorem Submit.valid (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (n : a₂ ∈ s₀.listed)
    (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (p : Submit c L step s₀ tag a₁ a₂ s₁ ans R tr) :
    Outcome A S L c okay s₀ s₁ a₁ a₂ x y ans R 0 := by
  rw [←l.2,←r.2]
  cases p with
  | @run b t p R tr w =>
    have e := w.valid g (u.deck n) u.good
    obtain ⟨h,f⟩ := u.transfer e.sound.valid w.persists w.same e.state
    have z : Roof L c.H (s₀.book.val a₁) (s₀.book.val a₂) R :=
      ⟨e.bound.1,fun i m q _ => e.bound.2 i m q⟩
    have l' := w.persists.value _ l.1
    have r' := w.persists.value _ r.1
    have v := w.answer g (u.deck n) u.good
    cases ans with
    | none =>
      obtain ⟨q,j⟩ := h.attach l' r' v.2
      exact ⟨q,f.chain j,⟨joined_key,v.1.trans belongs⟩,z⟩
    | some => exact ⟨h,f,v,z⟩

omit [Fintype I] in
theorem Submit.unique (u : Deck.Unique step) {ans₁ : Option (Plan I K)} {tr' : Lane.Tree I}
    (p : Submit c L step s₀ tag a₁ a₂ s₁ ans R tr)
    (q : Submit c L step s₀ tag a₁ a₂ s₂ ans₁ V tr') :
    s₁ = s₂ ∧ ans = ans₁ ∧ R = V ∧ tr = tr' := by
  cases p with
  | run w =>
    cases q with
    | run z =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := w.unique u z
      exact ⟨rfl,rfl,rfl,rfl⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
