import FastLDMI.Blocking.Pipe.Chit

/-! Driver A. Only the provisional palette and the diagonal comparisons enter the search. At a split the ordinary column is requested for the receiver, independently of that receiver's later choice. -/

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

inductive ContextA (I K : Type) where
  | stop
  | root (x y : I → K) (k : I)
  | left (sl : Lane I K) (k : I) (tail : ContextA I K)
  | right (sl : Lane I K) (tail : ContextA I K)

inductive Front (I X K : Type) where
  | idle (φ : I → I) (z : X → X)
  | notify (φ : I → I) (z : X → X) (j : Packet I X K)
  | root (φ : I → I) (z : X → X) (x y : I → K)
  | look (φ : I → I) (z : X → X) (sl : Lane I K) (v : ContextA I K)
  | back (φ : I → I) (z : X → X) (U : Finset I) (v : ContextA I K)

def inspect (A : I → I → K) (T : Finset I) (c : Machine I X) :
    Driver I (Packet I X K) (Chit I X K) (Front I X K)
  | .idle φ z => .need (.notify φ z)
  | .notify φ z j =>
    if z j.a = z j.b then .give (ink (toll φ) (.item j false)) (.idle φ z)
    else .give (ink (toll φ) (.item j true)) (.root φ (fuse z j.a j.b) j.x j.y)
  | .root φ z x y =>
    match probe c.row c.H x y with
    | none => .give (ink (toll φ) .leaf) (.back φ z ∅ .stop)
    | some k => .give (ink (toll φ) (.fork k))
        (.look φ z (Lane.start T φ x y k) (.root x y k))
  | .look φ z sl v =>
    match probe c.row c.H sl.screen (A sl.j) with
    | none => .give (ink (toll φ) .leaf) (.back φ z sl.Seats v)
    | some k => .give (ink (toll φ) (.fork k))
        (.look φ z (Lane.first T φ A sl k) (.left sl k v))
  | .back φ z U .stop => .give pause (.idle (repaint U φ) z)
  | .back φ z U (.root x y k) => .give pause (.look φ z (Lane.follow U x y k) .stop)
  | .back φ z U (.left sl k v) =>
    .give pause (.look φ z (Lane.second A sl k U) (.right sl v))
  | .back φ z U (.right sl v) => .give pause (.back φ z (sl.Seats ∪ U) v)

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
