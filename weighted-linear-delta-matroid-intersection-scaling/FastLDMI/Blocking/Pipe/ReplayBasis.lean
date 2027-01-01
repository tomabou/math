import FastLDMI.Blocking.Pipe.ServiceMatch

/-! A replay consists solely of real receiver events. It has the same final state, outcome, and a subset of the upper payment. -/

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

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

def Replayed (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (step : Deck.Child X Y I K) (b : Receiver X I K Y) (qs : List (Packet I X K))
    (b' : Receiver X I K Y) (R : Finset I) (w : Bool) :=
  ∃ ys a, Stream A S L c step b qs ys a ∧
    a.final = b' ∧ a.paid ⊆ R ∧ wins a.reply = w

theorem Replayed.pad (r : Replayed A S L c step b qs b₁ R win)
    (v : R ⊆ W) : Replayed A S L c step b qs b₁ W win := by
  obtain ⟨ys,a,t,y,p,u⟩ := r
  exact ⟨_,_,t,y,p.trans v,u⟩

theorem Replayed.pass (v : Receive A S L c step b j a)
    (e : a.reply = .loss W)
    (p : Replayed A S L c step a.final qs b₁ U win) :
    Replayed A S L c step b (j :: qs) b₁ (a.paid ∪ U) win := by
  obtain ⟨ys,t,u,r,z,f⟩ := p
  exact ⟨_,_,.more v e u,r,union_subset_union Subset.rfl z,f⟩

theorem replay_win (g : Deck.Good A S L c.H okay step)
    (d : Services A S L c okay step p service)
    (u : Receptive A S L c okay b)
    (m : service b letter b₁ (.win plan) R)
    (v : Coherent c S L F b.tape (readMail p c S L [letter]))
    (n : Space c (L \ S) n₀ b F) :
    Replayed A S L c step b (readMail p c S L [letter]) b₁ R true := by
  rw [readMail_cons] at v ⊢
  by_cases h : spot c.row L letter.x = none
  · have f := (d.quiet m h).2.1
    contradiction
  rw [if_neg h] at v ⊢
  obtain ⟨a,t,l,r,z⟩ := d.delivery g u m h v.first n.room
  exact ⟨_,_,Stream.win t r,l,subset_of_eq z,by rw [r];rfl⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
