import FastLDMI.Blocking.Pipe.GateCount

/-! One receiver maintains a provisional palette, verified palette, input component forest and traversal tape. -/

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

structure Receiver (X I K Y : Type) where
  tape : Tape X I K Y
  forecast : I → I
  truth : I → I
  gate : X → X

structure Arrival (X I K Y : Type) where
  final : Receiver X I K Y
  reply : Reply I K
  paid : Finset I
  active : ℕ
  retained : ℕ
  visits : ℕ
  scheduled : ℕ

def Receiver.skip (b : Receiver X I K Y) (j : Packet I X K) : Arrival X I K Y :=
  let s := j.start b.tape
  ⟨{b with tape := s},.loss (s.book.hold j.b),∅,0,0,0,0⟩

def Receiver.advance (b : Receiver X I K Y) (T : Finset I) (j : Packet I X K)
    (t : Lane.Tree I) (p : Notice X I K Y) : Arrival X I K Y :=
  let out := match p.reply with
    | .loss W => Receiver.mk p.next (over T b.forecast t.visited)
      (over T b.truth W) (fuse b.gate j.a j.b)
    | .win _ => {b with tape := p.next}
  ⟨out,p.reply,p.paid,1,part t p.paid,p.visits,units t⟩

inductive Receive (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (step : Deck.Child X Y I K) (b : Receiver X I K Y) (j : Packet I X K) :
    Arrival X I K Y → Prop where
  | skip : b.gate j.a = b.gate j.b → Receive A S L c step b j (b.skip j)
  | call {t p} :
      b.gate j.a ≠ b.gate j.b →
      Lane.Ask c.row (L \ S) c.H b.forecast A j.x j.y t
        (cluster (L \ S) b.forecast t.visited) →
      Compare A S L c step b.forecast b.truth (j.start b.tape) (j.supply t) p →
      Receive A S L c step b j (b.advance (L \ S) j t p)

structure Receptive (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (b : Receiver X I K Y) : Prop where
  ready : Ready A S L c okay b.tape
  context : Context A S L c b.forecast b.truth
  gate : Agree b.gate b.tape.book

structure Traced (c : Machine I X) (T : Finset I) (F : Finset X)
    (r : Courier step) (b : Receiver X I K Y) : Prop where
  access : Access c T F
  exposed : Exposed c T F b.forecast
  active : F ⊆ b.tape.book.used
  legal : Reportable c T F b.tape r

end Memo
end
end FastLDMI.Blocking.Route.Pipe
