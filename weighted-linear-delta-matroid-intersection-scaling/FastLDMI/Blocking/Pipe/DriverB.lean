import FastLDMI.Blocking.Pipe.OuterB

/-! Combined forward interpreter. Every instruction is total even on a malformed continuation after the real winning output. The two read modes consume exactly one preorder tag per move. -/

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

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

def ingest (φ : I → I) (s : ActiveTape X I K) : Chit I X K → Cursor I X K
  | .item j true => .start ⟨φ,.root j,.stop⟩ (j.start s)
  | .item j false => .idle φ (j.start s)
  | _ => .idle φ s

def dig (q : TaskB I X K) (s : ActiveTape X I K) : Chit I X K → Cursor I X K
  | .fork k => .branch q s k
  | _ => .bottom q s

def eat (q : TaskB I X K) (s : ActiveTape X I K) (n : ℕ) (U : Finset I) :
    Chit I X K → Cursor I X K
  | .fork k => .swallow q s (n+1) (insert k U)
  | _ =>
    match n with
    | 0 => .confirm q s U
    | r+1 => .swallow q s r U

def followB (mode : Bool) (A : I → I → K) (S L : Finset I) (c : Machine I X) :
    DriveB I X K
  | .idle φ m => .need (ingest φ m)
  | .start q m => .give pause (chooseB c q m q.face.left (q.face.right c))
  | .read q m => .need (dig q m)
  | .branch q m k =>
    .give (spend mode (weight A k q.face)) (branchB A (L \ S) c q m k)
  | .bottom q m => .give pause (bottomB L c q m)
  | .flat q m a b =>
    .give (spend mode (slope c.row c.H (m.book.val a) (m.book.val b))) (flatB L c q m a b)
  | .walk q m sk e t x h => descent c q m sk e t x h
  | .pop q m sk e h => .give pause (unwound q m sk e h)
  | .swallow q m n U => .need (eat q m n U)
  | .confirm q m V =>
    .give pause (.back q.φ (tie m q.face.left (q.face.right c)) q.tail V)
  | .back φ m h V => .give pause (afterB A (L \ S) c φ m V h)

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
