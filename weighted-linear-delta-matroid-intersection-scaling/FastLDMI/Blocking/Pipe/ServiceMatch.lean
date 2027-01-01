import FastLDMI.Blocking.Pipe.TotalExtension

/-! Any sound service agreeing on the procedure's domain must give precisely the receiver's own result on an admissible request. -/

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

structure Services (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (step : Deck.Child X Y I K) (p : Ports X)
    (service : Sink X (Receiver X I K Y) I K) : Prop
    extends SoundSink A S L service where
  agrees : ∀ b m t q R, Procedure A S L c okay step b (m.pack p c (L \ S)) t q R →
    service b m t q R

theorem Services.build (g : Deck.Good A S L c.H okay step)
    (k : Deck.Unique step) (w : Wiring c (L \ S) μ budget p) (n : 2 ≤ budget)
    (s : Seeded A S L c n₀ μ) (u : okay y₀) :
    Services A S L c okay step p
      (extendProcedure A S L c okay step p (c.launch (L \ S) A y₀ μ)) :=
  ⟨extension_sound g k w n s u,fun _ _ _ _ _ v => .inl v⟩

theorem Services.quiet (d : Services A S L c okay step p service)
    (m : service b letter b₁ q₀ R) (h : spot c.row L letter.x = none) :
    b₁ = b ∧ q₀ = .loss ∅ ∧ R = ∅ :=
  d.unique _ _ _ _ _ _ _ _ m (d.agrees _ _ _ _ _
    (.quiet h (d.returns _ _ _ _ _ m).1))

theorem Services.delivery (g : Deck.Good A S L c.H okay step)
    (d : Services A S L c okay step p service)
    (u : Receptive A S L c okay b)
    (m : service b letter b₁ q₀ R) (h : spot c.row L letter.x ≠ none)
    (v : Admissible c S L F b.tape (letter.pack p c (L \ S)))
    (n : roomFor c (L \ S) b ≤ b.tape.spare.length) :
    ∃ a, Receive A S L c step b (letter.pack p c (L \ S)) a ∧
      a.final = b₁ ∧ a.reply = q₀ ∧ a.paid = R := by
  obtain ⟨a,t⟩ := receive g u v n
  have z := d.agrees b letter _ _ _
    (.real h (d.returns _ _ _ _ _ m).1 t (t.valid g u v n))
  exact ⟨_,t,d.unique _ _ _ _ _ _ _ _ z m⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
