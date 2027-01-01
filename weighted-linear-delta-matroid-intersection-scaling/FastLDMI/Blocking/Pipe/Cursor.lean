import FastLDMI.Blocking.Pipe.Stencil

/-! First-order control states of processor B. All three stacks contain scalar fields, references to inputs, or already produced suffix vectors. No stack stores a child answer. -/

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

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

inductive Face (I X K : Type) where
  | root (j : Packet I X K)
  | inner (sl : Lane I K) (name : X)

def Face.left : Face I X K → X
  | .root j => j.a
  | .inner _ a => a

def Face.right (c : Machine I X) : Face I X K → X
  | .root j => j.b
  | .inner sl _ => c.ord sl.j

def Face.arg (q : Argument I X K) : Face I X K := .root ⟨q.a,q.b,q.x,q.y⟩
def Face.job (j : Job I X K) : Face I X K := .inner j.lane j.name

inductive TrailB (I X K : Type) where
  | stop
  | first (f : Face I X K) (k : I) (loan : Option (X × X)) (next : TrailB I X K)
  | second (f : Face I X K) (k : I) (loan : Option (X × X))
      (opened : Finset I) (next : TrailB I X K)

structure TaskB (I X K : Type) where
  φ : I → I
  face : Face I X K
  tail : TrailB I X K

inductive Hook (I X K : Type) where
  | stop
  | tie (a b : X) (tail : Hook I X K)
  | resume (a : X) (tag : Option X) (x : I → K) (tail : Hook I X K)

inductive Cursor (I X K : Type) where
  | idle (φ : I → I) (s : ActiveTape X I K)
  | start (q : TaskB I X K) (s : ActiveTape X I K)
  | read (q : TaskB I X K) (s : ActiveTape X I K)
  | branch (q : TaskB I X K) (s : ActiveTape X I K) (k : I)
  | bottom (q : TaskB I X K) (s : ActiveTape X I K)
  | flat (q : TaskB I X K) (s : ActiveTape X I K) (a b : X)
  | walk (q : TaskB I X K) (s : ActiveTape X I K) (skip : Bool)
      (e : X) (tag : Option X) (x : I → K) (h : Hook I X K)
  | pop (q : TaskB I X K) (s : ActiveTape X I K) (skip : Bool)
      (e : X) (h : Hook I X K)
  | swallow (q : TaskB I X K) (s : ActiveTape X I K) (n : ℕ) (V : Finset I)
  | confirm (q : TaskB I X K) (s : ActiveTape X I K) (V : Finset I)
  | back (φ : I → I) (s : ActiveTape X I K) (trail : TrailB I X K) (V : Finset I)

abbrev IOState (I X K : Type) := Act I (Chit I X K) (Mail X I K) (Cursor I X K)
abbrev DriveB (I X K : Type) := Driver I (Chit I X K) (Mail X I K) (Cursor I X K)

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
