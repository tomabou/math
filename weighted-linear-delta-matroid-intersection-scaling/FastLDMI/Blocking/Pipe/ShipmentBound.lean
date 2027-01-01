import FastLDMI.Blocking.Pipe.Shipment

/-! Verification of a shipment's output, trace, and charge for all actual relative queries in the same period. -/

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

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

variable {result : Journal X (Receiver X I K d.Queue) I K} {r₀ : Arrival X I K d.Queue}
    {rs₀ : List (Arrival X I K d.Queue)}

def grown (U H : Finset I) (w : ℕ) := w + 2 * (U ∩ H).card + 1

theorem grown_le (n : 2 * U.card + width + (depth + 1) ≤ cap) :
    2 * (U \ H).card + grown U H width + depth ≤ cap := by
  have v := card_sdiff_add_card_inter U H
  unfold grown
  omega

theorem Covered.mono (d : Covered φ T U R) (r : V ⊆ R) : Covered φ T U V :=
  fun _ m => d _ (r m)

theorem Shipment.actual (l : Seeded A S L c cap μ)
    (g : SoundSink A S (L \ c.H) d.sink)
    (u : Native c (L \ S) U) (v : Covered c.base (L \ S) U R)
    (h : 2 * U.card + width ≤ cap)
    (a : Shipment A S L U c μ p width d result R win rs₀ r₀) :
    StageResult c A S L U width d.dispatcher Journal.meter (fun _ => True)
      d.first μ (readMail p c S L result.log) rs₀ r₀ ∧
    r₀.retained ≤ 6 * r₀.active + 4 * (U ∩ c.H).card := by
  have y := (v.mono a.charged).required l.scheme.later
  exact ⟨a.ran.result g.logged journal_meter Link.start_quiet trivial l u a.input h y,
    a.ran.marks g.logged journal_meter Link.start_quiet trivial l u a.input h y⟩

theorem Shipment.down (l : Seeded A S L c cap μ)
    (g : SoundSink A S (L \ c.H) d.sink)
    (u : Native c (L \ S) U) (v : Covered c.base (L \ S) U R)
    (h : 2 * U.card + width ≤ cap)
    (a : Shipment A S L U c μ p width d result R win rs₀ r₀) :
    Feed A S (L \ c.H) (U \ c.H) c μ cap (grown U c.H width) d
      r₀.final.tape.child r₀.paid win := by
  have t := (a.actual l g u v h).1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [earlier_rows];exact u.earlier
  · rw [earlier_rows];exact v.earlier l.scheme a.charged
  · rw [←a.ended];exact t.child
  · rw [earlier_rows];exact t.limited.output
  · rw [earlier_rows];exact t.sent
  have m := t.limited.calls
  unfold serialBudget
  change r₀.final.tape.child.serial ≤ _ at m
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
