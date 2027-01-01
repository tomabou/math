import FastLDMI.Blocking.Pipe.Revenue

/-! A transient residual borrows one name. On a returned failure that name and the residual remain in the same group, also when a whole child was bypassed. -/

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

def Notice.connect (p : Notice X I K Y) (a b : X) : Notice X I K Y :=
  p.confirm a b p.reply

theorem Notice.connect_key (n : p₁.reply = .loss W) :
    (p₁.connect a₁ a₂).next.book.key a₁ = (p₁.connect a₁ a₂).next.book.key a₂ := by
  unfold connect
  rw [n]
  exact joined_key

theorem Verified.connect (p : Verified A S L c okay s₀ x y c₀ p₀)
    (l : Names p₀.next.book a₁ z) (r : Names p₀.next.book a₂ w)
    (v : ∀ W, p₀.reply = .loss W → Bound A S L W z w) :
    Verified A S L c okay s₀ x y c₀ (p₀.connect a₁ a₂) := by
  unfold Notice.connect
  cases e : p₀.reply with
  | loss W =>
    obtain ⟨u,t⟩ := p.post.attach l r (v _ e)
    exact ⟨u,p.growth.chain t,by
      have k := p.correct;rw [e] at k;exact k,p.roof⟩
  | win =>
    exact ⟨p.post,p.growth,by have k := p.correct;rw [e] at k;exact k,p.roof⟩

theorem residual (u : Bound A S L W x y) :
    Bound A S L W (Lane.residue x y k) x := by
  obtain ⟨p,f,l,r⟩ := u
  unfold Lane.residue Lane.pivoting Lane.waiting
  split
  · exact ⟨_,f,l.sub_mul r,l⟩
  exact ⟨_,f,r.sub_mul l,l⟩

theorem residual_other (u : Bound A S L W x y) :
    Bound A S L W (Lane.residue x y k) y := by
  obtain ⟨p,f,l,r⟩ := u
  unfold Lane.residue Lane.pivoting Lane.waiting
  split
  · exact ⟨_,f,l.sub_mul r,r⟩
  exact ⟨_,f,r.sub_mul l,r⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
