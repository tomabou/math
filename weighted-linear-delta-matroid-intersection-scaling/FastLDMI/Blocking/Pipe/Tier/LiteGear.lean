import FastLDMI.Blocking.Pipe.Tier.LiteLockerTime

/-! Compressed desk controls. Only the slab index set can occur in a raw pending mask. The active tape lives in a single mutable locker, separate from the persistent recursion stack. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}
local notation "Pk" => Packet I X K
local notation "Sh" => Shipment I X K
local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Mk" => Stroke I X K
local notation "Ml" => Mail X I K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Ps" => List (Option I)

inductive Scene (I X K : Type)
  | root (j : Packet I X K)
  | inner (l : Mini I K) (a : X)

inductive Trail (I X K : Type)
  | stop
  | first (f : Scene I X K) (k : I) (loan : Option (X × X)) (t : Trail I X K)
  | second (f : Scene I X K) (k : I) (loan : Option (X × X))
      (openMask : Finset I) (t : Trail I X K)

structure Duty (I X K : Type) where
  color : I → I
  scene : Scene I X K
  stack : Trail I X K

inductive Gear (I X K : Type)
  | idle (p : I → I)
  | start (j : Duty I X K)
  | read (j : Duty I X K)
  | branch (j : Duty I X K) (k : I)
  | bottom (j : Duty I X K)
  | flat (j : Duty I X K) (a b : X)
  | walk (j : Duty I X K) (sk : Bool) (e : X) (tag : Option X) (x : I → K) (h : Hook I X K)
  | pop (j : Duty I X K) (sk : Bool) (e : X) (h : Hook I X K)
  | swallow (j : Duty I X K) (n : ℕ) (U : Finset I)
  | confirm (j : Duty I X K) (U : Finset I)
  | back (p : I → I) (stack : Trail I X K) (U : Finset I)

def Scene.pack (H : Finset I) : Fa → Scene I X K
  | .root j => .root j
  | .inner l a => .inner (Mini.store H id l) a

def Scene.left : Scene I X K → X
  | .root j => j.a
  | .inner _ a => a

def Scene.right (c : Machine I X) : Scene I X K → X
  | .root j => j.b
  | .inner l _ => c.ord l.j

theorem Scene.left_ok (H : Finset I) (f : Fa) :
    (Scene.pack H f).left = f.left := by cases f <;> rfl

theorem Scene.right_ok (c : Machine I X) (H : Finset I) (f : Fa) :
    (Scene.pack H f).right c = f.right c := by cases f <;> rfl

def Trail.pack (H : Finset I) : TrailB I X K → Trail I X K
  | .stop => .stop
  | .first f k loan t => .first (Scene.pack H f) k loan (pack H t)
  | .second f k loan U t => .second (Scene.pack H f) k loan U (pack H t)

def Duty.pack (H : Finset I) (j : Tb) : Duty I X K :=
  ⟨view H j.φ,Scene.pack H j.face,Trail.pack H j.tail⟩

def Gear.pack (H : Finset I) : Cu → Gear I X K
  | .idle p _ => .idle (view H p)
  | .start j _ => .start (Duty.pack H j)
  | .read j _ => .read (Duty.pack H j)
  | .branch j _ k => .branch (Duty.pack H j) k
  | .bottom j _ => .bottom (Duty.pack H j)
  | .flat j _ a b => .flat (Duty.pack H j) a b
  | .walk j _ sk e tag x h => .walk (Duty.pack H j) sk e tag x h
  | .pop j _ sk e h => .pop (Duty.pack H j) sk e h
  | .swallow j _ n U => .swallow (Duty.pack H j) n U
  | .confirm j _ U => .confirm (Duty.pack H j) U
  | .back p _ t U => .back (view H p) (Trail.pack H t) U

def tape : Cu → Ta
  | .idle _ m | .start _ m | .read _ m | .branch _ m _ | .bottom _ m | .flat _ m _ _
  | .walk _ m _ _ _ _ _ | .pop _ m _ _ _ | .swallow _ m _ _ | .confirm _ m _
  | .back _ m _ _ => m

structure Station {X : Type} [LinearOrder X] {d : Arms.Dag.Order X}
    (q : Room d) (I K : Type) where
  gear : Gear I X K
  locker : Locker q I K
  stock : Finset I
  cold : X → Option I
  pending : List (Option I)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

