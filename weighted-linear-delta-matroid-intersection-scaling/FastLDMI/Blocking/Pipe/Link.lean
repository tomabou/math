import FastLDMI.Blocking.Pipe.Slab

/-! Nested stage state and service, packaged existentially so each layer has its own progress state. -/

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

structure Link (X I K : Type) where
  State : Type
  sink : Sink X State I K
  start : State

namespace Link
variable {d : Link X I K}

abbrev Queue (d : Link X I K) := Journal X d.State I K
abbrev child (d : Link X I K) := logged d.sink
abbrev dispatcher (d : Link X I K) := journal d.sink
def first (d : Link X I K) : d.Queue := ⟨d.start,[]⟩

def bottom (o : Arms.Dag.Order I) (S : Finset I) : Link X I K where
  State := Unit
  sink := fun _ m _ q R =>
    Signal S m.y ∧ q = source o S m.y m.x ∧ R = ∅
  start := ()

def push (d : Link X I K) (A : I → I → K) (S L : Finset I)
    (c : Machine I X) (μ : List X) (p : Ports X) : Link X I K where
  State := Receiver X I K d.Queue
  sink := extendProcedure A S L c (fun _ => True) d.child p
    (c.launch (L \ S) A d.first μ)
  start := c.launch (L \ S) A d.first μ

theorem bottom_sound (g : Tri A) :
    SoundSink A S S (bottom (X:=X) o S).sink := by
  refine ⟨fun _ _ u => ⟨(),_,_,u,rfl,rfl⟩,?_,?_⟩
  · intro u m v q R h
    obtain ⟨k,rfl,rfl⟩ := h
    exact ⟨k,(source_ok o g k).swap,empty_subset _⟩
  intro u m v q R w a U l r
  exact ⟨rfl,l.2.1.trans r.2.1.symm,l.2.2.trans r.2.2.symm⟩

theorem start_quiet :
    Quiet d.dispatcher Journal.meter d.first := journal_quiet

theorem push_service (g : SoundSink A S (L \ c.H) d.sink)
    (w : Wiring c (L \ S) μ budget p) (n : 2 ≤ budget)
    (s : Seeded A S L c n₀ μ) :
    Services A S L c (fun _ => True) d.child p (d.push A S L c μ p).sink :=
  .build g.logged g.unique.logged w n s trivial

end Link

end Memo
end
end FastLDMI.Blocking.Route.Pipe
