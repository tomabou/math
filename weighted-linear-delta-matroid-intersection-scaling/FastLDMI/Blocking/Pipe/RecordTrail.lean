import FastLDMI.Blocking.Pipe.Provenance

/-! Closing a task cannot create, drop or reorder any requests to its child. -/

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

def Arranged (step : Deck.Child X Y I K) (s : Tape X I K Y) (p : Notice X I K Y) :=
  Trail step s.child p.next.child p.paid (wins p.reply)

theorem Arranged.seal (p : Arranged step s₀ p₀) :
    Arranged step s₀ ((p₀.seal T ψ a₁ a₂ U V).retire W) := by
  have t : Arranged step s₀ (p₀.seal T ψ a₁ a₂ U V) := by
    unfold Arranged Notice.seal
    unfold Arranged at p
    cases e : p₀.reply <;> rw [e] at p <;> exact p
  unfold Arranged at t ⊢
  rw [Notice.reply_retire,Notice.next_retire]
  exact t.pad Notice.charged

theorem Arranged.connect (p : Arranged step s₀ p₀) :
    Arranged step s₀ (p₀.connect a₁ a₂) := by
  unfold Arranged Notice.connect
  unfold Arranged at p
  cases e : p₀.reply <;> rw [e] at p <;> exact p

theorem Arranged.returnName (p : Arranged step s₀ p₀) :
    Arranged step s₀ (j₀.returnName A s₀ k p₀) := by
  unfold Job.returnName
  split
  · exact p
  exact p.connect

theorem Arranged.won (p : Arranged step s₀ p₀) (e : p₀.reply = .win plan) :
    Arranged step s₀ (wonNotice A S L ψ k p₀ plan) := by
  unfold Arranged at p
  rw [e] at p
  exact p.pad (subset_insert ..)

theorem Arranged.start (p : Arranged step (j₀.load A s₀ k) p₀) :
    Arranged step s₀ p₀ := by
  unfold Job.load at p
  split at p <;> exact p

theorem Arranged.cont (p : Arranged step s₀ p₀) (e : p₀.reply = .loss W)
    (q : Arranged step p₀.next p₁) :
    Arranged step s₀ (j₀.cont A L k W p₀ p₁) := by
  unfold Arranged at p q ⊢
  rw [e] at p
  simp only [Job.cont]
  have t := (Trail.more p q).pad (subset_insert k _)
  cases z : p₁.reply <;> rw [z] at t <;> exact t

end Memo
end
end FastLDMI.Blocking.Route.Pipe
