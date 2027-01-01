import FastLDMI.Blocking.Pipe.Notice

/-! Sealing commits exactly the supplied literal failure mask. The value of this mask never controls the choice of the next operation. -/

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

def Notice.confirm (p : Notice X I K Y) (a b : X) (r : Reply I K) :
    Notice X I K Y :=
  { p with
    next := match r with
      | .loss W => p.next.attach a b W
      | .win _ => p.next
    reply := r }

def Notice.seal (p : Notice X I K Y) (T : Finset I) (ψ : I → I)
    (a b : X) (U V : Finset I) :=
  p.confirm a b (cover T ψ U V p.reply)

def Notice.out (s : Tape X I K Y) (a : X) (ans : Option (Plan I K))
    (R : Finset I) (tr : Lane.Tree I) : Notice X I K Y :=
  ⟨s,response s.book a ans,R,tr.splits⟩

theorem Outcome.notice (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (p : Outcome A S L c okay s₀ s₁ a₁ a₂ x y ans R c₀) (tr : Lane.Tree I) :
    Verified A S L c okay s₀ x y c₀ (Notice.out s₁ a₂ ans R tr) :=
  ⟨p.post,p.growth,p.result.answer p.post.valid (p.growth.names l) (p.growth.names r),p.roof⟩

theorem Verified.confirm (p : Verified A S L c okay s₀ x y c₀ p₀)
    (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (t : Receipt A S L x y p₀.paid W q₀) :
    Report A S L c okay s₀ a₁ a₂ x y W c₀ (p₀.confirm a₁ a₂ q₀) := by
  cases q₀ with
  | win =>
    exact ⟨⟨p.post,p.growth,t.correct,p.roof⟩,t.includes,fun _ e => by contradiction⟩
  | loss M =>
    obtain ⟨a,b⟩ := p.post.attach (p.growth.names l) (p.growth.names r) t.correct.2
    exact ⟨⟨a,p.growth.chain b,t.correct,p.roof⟩,t.includes,fun _ _ => joined_key⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
