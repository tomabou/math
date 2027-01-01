import FastLDMI.Blocking.Pipe.Scalar.LabelSetup

/-! Resident data for one prefix search, including all seeds reused from immutable memory. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

open Control
variable {μ : List X} {hs : List (Finset I)} {width depth cap : ℕ}
    {D : Type} {p : I → I}

variable {mode : Bool} {batch limit : ℕ} {bids : List (Bid D I K)}
namespace Setup
local notation "Nrows" => Fintype.card I

structure Kit (I K : Type) [Fintype I] (cap : ℕ) where
  codes : Bank.Label (Fintype.card I) cap → Fields (Fintype.card I) cap
  ord : I → Bank.Label (Fintype.card I) cap
  names : List (Bank.Label (Fintype.card I) cap)
  clear : Finset I
  zero : I → K
  neutral : Bank.Label (Fintype.card I) cap → Bank.Label (Fintype.card I) cap
  masks : List (Finset I)
  seeds : List (Seed I (Bank.Label (Fintype.card I) cap) K)

def blankRow (K : Type) [Field K] [DecidableEq K] (d : Axis I) :
    Code K (4+d.len*5) (fun _ : Unit => (0 : I → K)) := .tab d (Code.zero K _)

def identityTable (K : Type) [Field K] [DecidableEq K] (d : Axis X) :
    Code K (4+d.len*5) (fun _ : Unit => (@id X)) := .tab d (Code.right K _ _)

def emptySet (K : Type) [Field K] [DecidableEq K] (o : Arms.Dag.Order I) :=
  invoke (clearCode K o.axis) ()

def bootOps :=
  2*(fields 2+2*arith1+2*arith1)+2*(arith1+arith1)+2*arith1+
  callWith 2+callWith 2+callWith 2+3*callWith 1+callWith 2+callWith 4+callWith 4+
  formNode 8+formNode 5+3*formNode 4+formNode 8+produce 1

def compile (o : Arms.Dag.Order I) (h : DenseRow o) (A : I → I → K)
    (S L : Finset I) (φ : I → I) (width depth cap : ℕ) (mode : Bool) :
    MM.Result (Kit I K cap) :=
  let y := labels Nrows cap
  let r := rows o h cap
  let a := slotNames Nrows cap
  let z := emptySet K o
  let x := invoke (blankRow K o.axis) ()
  let i := invoke (identityTable K (Bank.order Nrows cap).axis) ()
  let t := invoke (omitCode K o.axis) (L,S)
  let b := prepareBands K o t.value width depth
  let v := seedLine (zone o A S L φ cap mode) a.value L b.value
  ⟨⟨y.value,r.value,a.value,z.value,x.value,i.value,b.value,v.value⟩,
    bootOps+y.cost+r.cost+a.cost+z.cost+x.cost+i.cost+t.cost+b.cost+v.cost⟩

def canonical (o : Arms.Dag.Order I) (A : I → I → K)
    (S L : Finset I) (φ : I → I) (width depth cap : ℕ) (mode : Bool) : Kit I K cap :=
  let w := zone o A S L φ cap mode
  let hs := Bank.rows (L \ S) width depth
  ⟨fun a => (w.plan.slot.key a,w.ports.copyTag a,w.ports.serial a.val,w.stamp a.val),
    w.plan.ord,Bank.list _ _,∅,0,id,hs,expectedLine w (Bank.list _ _) L hs⟩

theorem compile_value (h : DenseRow o) :
    (compile o h A S L φ width depth cap mode).value =
      canonical o A S L φ width depth cap mode := by
  have k : Function.Injective (zone o A S L φ cap mode).plan.ord :=
    Bank.reverse.injective
  simp only [compile,canonical,slotNames_value,rows_value o h cap φ,
    prepareBands_value (K:=K) h,emptySet,invoke_value,seedLine_value _ k]
  congr 1
  exact funext (labels_value Nrows cap)

end Setup

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
