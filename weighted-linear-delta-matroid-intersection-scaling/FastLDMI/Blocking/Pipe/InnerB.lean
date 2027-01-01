import FastLDMI.Blocking.Pipe.Cursor

/-! Walking and relay transitions under the provisional assumption of a loss. Only the tag and the diagonal suffix are inspected in a recursive descent. Earlier entries are attached at dispatch. -/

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

def signalB (s : ActiveTape X I K) (e : X) (tag : Option X)
    (H : Finset I) (x : I → K) : Mail X I K :=
  ⟨s.child,tag,e,erase H x,s.book.val e⟩

def descent (c : Machine I X) (q : TaskB I X K) (s : ActiveTape X I K)
    (skip : Bool) (e : X) (tag : Option X) (x : I → K) (h : Hook I X K) :
    IOState I X K :=
  let δ := c.deck s e
  match δ.scan s.book x with
  | none =>
    .give ⟨some (signalB s e tag c.H x),none,false⟩
      (.pop q {s with child := s.child+1} skip e h)
  | some i =>
    .give ⟨none,some (c.base i),false⟩
      (.walk q s skip e (δ.proxy s.book i) (δ.value s.book i)
        (.resume (δ.which s.book i) tag x h))

def onExit (q : TaskB I X K) (s : ActiveTape X I K) (skip : Bool) : Cursor I X K :=
  if skip then .swallow q s 0 ∅ else .confirm q s ∅

def unwound (q : TaskB I X K) (s : ActiveTape X I K) (skip : Bool) (e : X) :
    Hook I X K → Cursor I X K
  | .stop => onExit q s skip
  | .resume a t x h => .walk q (tie s a e) skip e t x h
  | .tie a b h => .pop q (tie s a b) skip e h

def launchB (q : TaskB I X K) (s : ActiveTape X I K) (skip : Bool)
    (tag : Option X) (a e : X) (h : Hook I X K) : Cursor I X K :=
  .walk q s skip e tag (s.book.val a) (.tie a e h)

def relayB (c : Machine I X) (q : TaskB I X K) (s : ActiveTape X I K) (a b : X) :
    Cursor I X K :=
  launchB q s true (c.proxy s a) (c.replace s a) (c.replace s b) .stop

def chooseB (c : Machine I X) (q : TaskB I X K) (s : ActiveTape X I K)
    (a b : X) : Cursor I X K :=
  if s.book.key a = s.book.key b then onExit q s true
  else if c.proxy s b = none then
    if c.proxy s a = none then .read q s else relayB c q s b a
  else relayB c q s a b

def spend (mode : Bool) (k : K) : Spool.Pulse I (Mail X I K) :=
  ⟨none,none,mode && decide (k ≠ 0)⟩

def flatB (L : Finset I) (c : Machine I X) (q : TaskB I X K)
    (s : ActiveTape X I K) (a b : X) : Cursor I X K :=
  if spot c.row L (c.delta s a b) = none then .confirm q (tie s a b) ∅
  else
    let e := s.spare.headD a
    launchB q (c.load s a b e s.spare.tail) false none a e (.tie a b .stop)

def orientB (c : Machine I X) (q : TaskB I X K) (s : ActiveTape X I K)
    (a b : X) : Cursor I X K :=
  if spot c.row c.H (s.book.val a) = none then .flat q s b a else .flat q s a b

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
