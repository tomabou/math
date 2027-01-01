import FastLDMI.Blocking.Pipe.Scalar.Replay

/-! A compact decision stream from the row cursor. Each entry contains a bounded number of fields. Vectors use persistent handles. -/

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

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

variable {F₀ F₁ : Finset I}

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

namespace Scalar
variable [Fintype X] {w : Zone I X K}
inductive Opening (X : Type)
  | clear
  | same
  | proxy (a b a' b' : X)

inductive ForkKind
  | top
  | stay (near : Bool)
  | mix

structure ForkData (I X K : Type) where
  k : I
  kind : ForkKind
  loan : Option (X × X)
  value : I → K

inductive Stroke (I X K : Type)
  | issue (j : Packet I X K) (fresh : Bool)
  | beginAt (a b : X) (via : Opening X)
  | empty
  | wipe (write : Option (X × (I → K)))
  | flat (a b : X) (load : Option (X × (I → K) × Bool))
  | split (data : ForkData I X K)
  | descend (e : X) (pick : Option (I × X))

def opening (c : Machine I X) (m : ActiveTape X I K) (a b : X) : Opening X :=
  if m.book.key a = m.book.key b then .same
  else if c.proxy m b = none then
    if c.proxy m a = none then .clear
    else .proxy b a (c.replace m b) (c.replace m a)
  else .proxy a b (c.replace m a) (c.replace m b)

def wipeOut (c : Machine I X) (L : Finset I) (m : ActiveTape X I K) :
    Face I X K → Stroke I X K
  | .root _ => .wipe none
  | .inner l a =>
    if spot c.row L l.screen = none then .empty else .wipe (some (m.spare.headD a,l.screen))

def flatOut (c : Machine I X) (L : Finset I) (m : ActiveTape X I K) (a b : X) :=
  let z := c.delta m a b
  if spot c.row L z = none then none
  else some (m.spare.headD a,z,decide (slope c.row c.H (m.book.val a) (m.book.val b) = 0))

def topData (j : Packet I X K) (e : X) (k : I) : ForkData I X K :=
  ⟨k,.top,some (e,if j.y k = 0 then j.b else j.a),Lane.residue j.x j.y k⟩

def sideData (φ : I → I) (A : I → I → K) (l : Lane I K) (a e : X)
    (k : I) : ForkData I X K :=
  if A l.j k = 0
  then ⟨k,.stay (decide (l.j ≤ φ k)),none,Lane.residue l.screen (A l.j) k⟩
  else ⟨k,.mix,some (e,a),Lane.residue l.screen (A l.j) k⟩

def splitOut (φ : I → I) (A : I → I → K) (m : ActiveTape X I K) (k : I) :
    Face I X K → ForkData I X K
  | .root j => topData j (m.spare.headD j.a) k
  | .inner l a => sideData φ A l a (m.spare.headD a) k

def pickOut (δ : Deck I X) (b : Memo X I K) (x : I → K) :=
  (δ.scan b x).map (fun i => (i,δ.which b i))

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
