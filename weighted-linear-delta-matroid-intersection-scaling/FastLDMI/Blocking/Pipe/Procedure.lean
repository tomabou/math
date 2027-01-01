import FastLDMI.Blocking.Pipe.ChannelInput

/-! A partial lower procedure admits disjoint private requests or immediate zero-left losses. It is totalized only for proofs about arbitrary surrounding code. -/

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

def Mail.test (m : Mail X I K) (p : Ports X) : Packet I X K :=
  ⟨p.serial 0,p.serial 1,m.x,m.y⟩

inductive Procedure (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (step : Deck.Child X Y I K) (b : Receiver X I K Y)
    (j : Packet I X K) : Receiver X I K Y → Reply I K → Finset I → Prop where
  | quiet : spot c.row L j.x = none → Signal L j.y →
      Procedure A S L c okay step b j b (.loss ∅) ∅
  | real {a} : spot c.row L j.x ≠ none → Signal L j.y →
      Receive A S L c step b j a → Accepted A S L c okay b j a →
      Procedure A S L c okay step b j a.final a.reply a.paid

theorem Procedure.returns (v : Procedure A S L c okay step b j b₁ q₀ R) :
    Signal L j.y ∧ Correct A S L j.x j.y R q₀ ∧ R ⊆ L := by
  cases v with
  | quiet t m =>
    have g : Along L j.y j.x := ⟨0,fun i h => by rw [zero_mul];exact spot_none.mp t _ h⟩
    exact ⟨m,⟨empty_subset _,(Bound.simple m g).swap⟩,empty_subset _⟩
  | real _ m _ d => exact ⟨m,d.answer,d.roof.1⟩

theorem Procedure.unique (k : Deck.Unique step)
    (v : Procedure A S L c okay step b j b₁ q₀ R)
    (u : Procedure A S L c okay step b j b₂ q₁ U) :
    b₁ = b₂ ∧ q₀ = q₁ ∧ R = U := by
  cases v with
  | quiet t =>
    cases u with
    | quiet => exact ⟨rfl,rfl,rfl⟩
    | real => contradiction
  | real _ _ p =>
    cases u with
    | quiet => contradiction
    | real _ _ q =>
      obtain rfl := p.unique k q
      exact ⟨rfl,rfl,rfl⟩

theorem procedure_ready (g : Deck.Good A S L c.H okay step)
    (u : Receptive A S L c okay b) (n : roomFor c (L \ S) b ≤ b.tape.spare.length)
    (h : Signal L j.y) (v : Signal L j.x → Admissible c S L F b.tape j) :
    ∃ t q R, Procedure A S L c okay step b j t q R := by
  by_cases t : spot c.row L j.x = none
  · exact ⟨_,_,_,.quiet t h⟩
  have e := v (spot_lit t)
  obtain ⟨a,p⟩ := receive g u e n
  exact ⟨_,_,_,.real t h p (p.valid g u e n)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
