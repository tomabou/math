import FastLDMI.Blocking.Pipe.ReceiveStart

/-! Real completion of an arrival, including the case of an already connected input pair. -/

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

structure Accepted (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (b : Receiver X I K Y) (j : Packet I X K)
    (a : Arrival X I K Y) : Prop where
  state : Receptive A S L c okay a.final
  progress : Stage b.tape a.final.tape a.scheduled
  answer : Correct A S L j.x j.y a.paid a.reply
  roof : Roof L c.H j.x j.y a.paid
  bond : ∀ W, a.reply = .loss W → a.final.tape.book.key j.a = a.final.tape.book.key j.b

theorem Admissible.skip (u : Receptive A S L c okay b)
    (v : Admissible c S L F b.tape j) (e : b.gate j.a = b.gate j.b) :
    Accepted A S L c okay b j (b.skip j) := by
  obtain ⟨d,t,x,y⟩ := v.activate u.ready
  have z := u.gate.mono t.progress
  have l := z.eq e
  exact ⟨⟨d,u.context,z⟩,t,⟨empty_subset _,(d.valid.known y x l.symm).swap⟩,
    Roof.empty,fun _ _ => l⟩

theorem Delivered.accept (u : Receptive A S L c okay b)
    (v : Admissible c S L F b.tape j)
    (p : Delivered A S L c okay b.forecast (j.start b.tape) (j.supply t₀) p₀) :
    Accepted A S L c okay b j (b.advance (L \ S) j t₀ p₀) := by
  obtain ⟨d,t,x,y⟩ := v.activate u.ready
  have q := Report.toVerified p
  have r : Stage b.tape p₀.next (units t₀) := (t.chain q.growth).inc (by
    simp [Packet.supply])
  have h := u.gate.mono r.progress
  refine ⟨?_,by rw [Receiver.after];exact r,q.correct,q.roof,?_⟩
  · unfold Receiver.advance
    cases e : p₀.reply with
    | win => exact ⟨q.post,u.context,h⟩
    | loss W =>
      have ctx := Delivered.more (q:=j.supply t₀) u.context d p e
      have pairs : p₀.next.book.key j.a = p₀.next.book.key j.b := Report.paired p _ e
      have hz := h.fuse (q.growth.progress.sub x.1) (q.growth.progress.sub y.1) pairs
      exact ⟨q.post,ctx,hz⟩
  intro W e
  rw [Receiver.after]
  exact Report.paired p _ e

theorem Receive.valid (g : Deck.Good A S L c.H okay step)
    (u : Receptive A S L c okay b) (v : Admissible c S L F b.tape j)
    (n : roomFor c (L \ S) b ≤ b.tape.spare.length)
    (a₀ : Receive A S L c step b j a) :
    Accepted A S L c okay b j a := by
  cases a₀ with
  | skip e => exact v.skip u e
  | @call t _ _ q p =>
    exact Delivered.accept (t₀:=t) u v
      (p.valid g u.context (v.activate u.ready).1 (v.prepare u q) (fits u q n))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
