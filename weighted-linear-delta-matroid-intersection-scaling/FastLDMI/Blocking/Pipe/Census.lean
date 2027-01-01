import FastLDMI.Blocking.Pipe.ShipmentBound

/-! Load counters are projections of a real shipment, never free annotations. -/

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

structure Census where
  received : ℕ
  active : ℕ
  retained : ℕ
  visits : ℕ
  sent : ℕ

def Census.marks (x : Census) := x.retained - 6 * x.active

def measured (inputs : ℕ) (t : Arrival X I K d.Queue) : Census :=
  ⟨inputs,t.active,t.retained,t.visits,t.final.tape.child.serial⟩

def Census.controlled (cap : ℕ) (x : Census) :=
  x.received ≤ serialBudget cap ∧ x.active ≤ cap + 1 ∧ x.retained ≤ 14 * cap + 6 ∧
    x.visits ≤ 17 * cap + 6 ∧ x.sent ≤ serialBudget cap

theorem Shipment.control (l : Seeded A S L c cap μ)
    (g : SoundSink A S (L \ c.H) d.sink)
    (e : Feed A S L U c μ cap width (d.push A S L c μ p) result R win)
    (h : 2 * U.card + width ≤ cap)
    (a : Shipment A S L U c μ p width d result R win rs₀ r₀) :
    Census.controlled cap (measured (d:=d) result.serial r₀) ∧
      (measured (d:=d) result.serial r₀).marks ≤ 4 * (U ∩ c.H).card := by
  obtain ⟨v,t⟩ := a.actual l g e.active e.paid h
  have z := v.limited
  have q := z.active
  have l := z.retained
  have b := z.dfs
  have u := z.calls
  change r₀.final.tape.child.serial ≤ _ at u
  refine ⟨⟨e.length,?_,?_,?_,?_⟩,?_⟩ <;>
    simp only [measured,serialBudget,Census.marks] <;> omega

theorem Feed.congr (e : Feed A S L U c μ cap width d endq R win)
    {c' : Machine I X} (o : c.ord = c'.ord) (f : c.base = c'.base) :
    Feed A S L U c' μ cap width d endq R win := by
  refine ⟨?_,?_,e.history,?_,?_,e.length⟩
  · exact ⟨e.active.1,fun i m => by rw [←f];exact e.active.2 _ m⟩
  · rw [←f];exact e.paid
  · rw [←o];exact e.contract
  · rw [←o];exact e.labels

end Memo
end
end FastLDMI.Blocking.Route.Pipe
