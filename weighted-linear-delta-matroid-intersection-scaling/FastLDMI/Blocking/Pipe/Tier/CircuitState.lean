import FastLDMI.Blocking.Pipe.Tier.CircuitLayouts

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}


/-- The five handles are passed linearly. The last three are arrays or bitmaps.
Vector contents are referenced by a handle to a stored or delayed column. -/
structure Table {X : Type} [LinearOrder X] {d : Arms.Dag.Order X}
    (q : Room d) (I K : Type) [LinearOrder I] where
  pad : Pad I
  names : Registry q
  used : Finset X
  val : X → I → K
  mask : X → Pointer I

variable {q : Room d} {s : Table q I K} {b₀ : Memo X I K}

structure Stores (R : Frame I) (s : Table q I K) (b₀ : Memo X I K) : Prop where
  key : s.names.key = b₀.key
  used : s.used = b₀.used
  val : s.val = b₀.val
  mask : ∀ a, Describes R s.pad (s.mask a) (b₀.mask a)

theorem Stores.later (h : Stores R s b₀) (e : R.Refines R') : Stores R' s b₀ :=
  ⟨h.key,h.used,h.val,fun a => (h.mask a).later e⟩

theorem Stores.grow (h : Stores R s b₀) (e : s.pad.Ext p) :
    Stores R {s with pad := p} b₀ :=
  ⟨h.key,h.used,h.val,fun a => (h.mask a).grow e⟩

/-- Accounting unit for amortised registry operations, including the
associated scalar work. This rate only occurs in specifications. -/
def rate (q : Room d) := 2048*(q.term+1)

abbrev Op (q : Room d) (I K Y : Type) [LinearOrder I] :=
  Table q I K → Result (Table q I K × Y)

variable {Y : Type}

/-- The clock counts the actual directory operations. Credit only enters
this invariant, cancelling at each sequential composition. -/
structure Run (R : Frame I) (s : Table q I K) (b₀ : Memo X I K) (P : Pad I → Y → Prop)
    (v : Result (Table q I K × Y)) (n : ℕ) : Prop where
  ext : s.pad.Ext v.value.1.pad
  store : Stores R v.value.1 b₀
  post : P v.value.1.pad v.value.2
  growth : v.value.1.pad.next ≤ s.pad.next + n
  time : v.cost + v.value.1.names.credit ≤ n*rate q + s.names.credit

def trivialOut (I : Type) [LinearOrder I] (_ : Pad I) (_ : Unit) := True

def isMask (U : Finset I) (R : Frame I) (p : Pad I) (id : ℕ) := Mask R p id U
def isPlan (r : Option (Plan I K)) (R : Frame I) (p : Pad I)
    (u : Option (LayoutPlan I K)) := Maybe R p u r
def isAck (r : Reply I K) (R : Frame I) (p : Pad I) (u : Ack I K) := Echo R p u r


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
