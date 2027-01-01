import FastLDMI.Blocking.Pipe.Numbering

/-! Static disjoint ranges for ordinary names, renamed incoming tags, anonymous serials, and the local spare list. -/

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

structure Ports (X : Type) where
  copyTag : X → X
  serial : ℕ → X

def TerminalSlot (c : Machine I X) (T : Finset I) (μ : List X) (e : X) :=
  e ∉ T.image c.ord ∧ e ∉ μ

def transmitted (c : Machine I X) (T : Finset I) (μ : List X) (e : X) :=
  e ∈ T.image c.ord ∨ e ∈ μ

structure Wiring (c : Machine I X) (T : Finset I)
    (μ : List X) (q : ℕ) (p : Ports X) : Prop where
  order : StrictAnti c.ord
  ring : ∀ e ∈ μ, e ∉ T.image c.ord
  left : ∀ e, transmitted c T μ e → TerminalSlot c T μ (p.copyTag e)
  right : ∀ n < q, TerminalSlot c T μ (p.serial n)
  tags : ∀ e d, transmitted c T μ e → transmitted c T μ d → p.copyTag e = p.copyTag d → e = d
  numbers : ∀ n < q, ∀ m < q, p.serial n = p.serial m → n = m
  separate : ∀ e, transmitted c T μ e → ∀ n < q, p.copyTag e ≠ p.serial n

variable {p : Ports X} {budget : ℕ}

def Ports.rename (p : Ports X) (c : Machine I X) (T : Finset I) (e : X) :=
  if e ∈ (T \ c.H).image c.ord then e else p.copyTag e

def Mail.left (m : Mail X I K) (p : Ports X) (c : Machine I X) (T : Finset I) :=
  match m.tag with
  | some e => p.rename c T e
  | none => p.serial m.number

def Mail.pack (m : Mail X I K) (p : Ports X) (c : Machine I X) (T : Finset I) :
    Packet I X K :=
  ⟨m.left p c T,p.rename c T m.anchor,m.x,m.y⟩

def readMail (p : Ports X) (c : Machine I X) (S L : Finset I)
    (ms : List (Mail X I K)) : List (Packet I X K) :=
  (ms.filter fun m => (spot c.row L m.x).isSome).map (fun m => m.pack p c (L \ S))

theorem readMail_cons :
    readMail p c S L (letter :: ms) =
      if spot c.row L letter.x = none then readMail p c S L ms
      else (letter.pack p c (L \ S)) :: readMail p c S L ms := by
  cases h : spot c.row L letter.x <;> simp [readMail,h]

end Memo
end
end FastLDMI.Blocking.Route.Pipe
