import FastLDMI.Blocking.Pipe.Link

/-! A cascade of deterministic stages, from the last slab to the source rows. Each boundary has the same label capacity. -/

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

def serialBudget (cap : ℕ) := 31 * cap + 12

theorem serialBudget_two : 2 ≤ serialBudget cap := by unfold serialBudget;omega

inductive Cascade (A : I → I → K) (S : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (cap : ℕ) :
    Finset I → List (Finset I) → Link X I K → Prop where
  | bottom : Guide A S S →
      Cascade A S c μ p cap S [] (.bottom c.row S)
  | push {L H hs d} : Seeded A S L (c.slab H) cap μ →
      Wiring (c.slab H) (L \ S) μ (serialBudget cap) p →
      Cascade A S c μ p cap (L \ H) hs d →
      Cascade A S c μ p cap L (H :: hs) (d.push A S L (c.slab H) μ p)

theorem Cascade.sound (e : Cascade A S c μ p cap L hs d) :
    SoundSink A S L d.sink := by
  induction e with
  | bottom h => exact Link.bottom_sound h.upper
  | push l w _ ih =>
    exact (Link.push_service ih w serialBudget_two l).toSoundSink

structure Feed (A : I → I → K) (S L U : Finset I) (c : Machine I X)
    (μ : List X) (cap width : ℕ) (d : Link X I K)
    (q : d.Queue) (R : Finset I) (win : Bool) : Prop where
  active : Native c (L \ S) U
  paid : Covered c.base (L \ S) U R
  history : Trail d.child d.first q R win
  contract : Outbound c.ord A (L \ S) U width d.dispatcher Journal.meter q
  labels : Portable c.ord (L \ S) μ d.dispatcher q
  length : q.serial ≤ serialBudget cap

end Memo
end
end FastLDMI.Blocking.Route.Pipe
