import FastLDMI.Blocking.Pipe.RecordTrail

/-! The complete receiver action expands into a single earlier-service history ending in the same outcome. -/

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

theorem Visit.trail (p : Visit A S L c step φ ψ s₀ j₀ p₀) :
    Arranged step s₀ p₀ := by
  induction p with
  | @skip _ _ _ ans _ _ t =>
    apply Arranged.seal
    cases ans <;> exact t.trail
  | empty => apply Arranged.seal;exact Trail.stay
  | @flat _ _ _ _ _ ans _ _ _ _ _ _ w =>
    apply Arranged.seal
    cases ans <;> exact w.trail
  | win _ _ _ e ih =>
    apply Arranged.seal
    exact ih.start.won e
  | cont _ _ _ e _ ih jh =>
    apply Arranged.seal
    exact (ih.start.cont e jh).returnName

theorem Compare.trail (p : Compare A S L c step φ ψ s₀ q p₀) :
    Arranged step s₀ p₀ := by
  cases p with
  | @skip _ ans _ _ t =>
    apply Arranged.seal
    cases ans <;> exact t.trail
  | @flat _ ans _ _ _ _ w =>
    apply Arranged.seal
    cases ans <;> exact w.trail
  | win _ _ _ p e =>
    apply Arranged.seal
    exact (Arranged.won (s₀:=s₀) p.trail e)
  | @cont _ _ k _ _ t _ r _ _ _ p e q =>
    apply Arranged.seal
    apply Arranged.connect
    have u : Arranged step s₀ t := p.trail
    have v := q.trail
    unfold Arranged at u v ⊢
    rw [e] at u
    simp only [Argument.cont]
    have z := (Trail.more u v).pad (subset_insert k _)
    cases h : r.reply <;> rw [h] at z <;> exact z

theorem Receive.trail (p : Receive A S L c step b j a) :
    Trail step b.tape.child a.final.tape.child a.paid (wins a.reply) := by
  cases p with
  | skip =>
    change Trail _ _ (j.start b.tape).child ∅ false
    rw [Packet.static.1]
    exact .stay
  | call _ _ w =>
    have p := w.trail
    unfold Arranged at p
    rw [Packet.static.1] at p
    rw [Receiver.after]
    exact p

end Memo
end
end FastLDMI.Blocking.Route.Pipe
