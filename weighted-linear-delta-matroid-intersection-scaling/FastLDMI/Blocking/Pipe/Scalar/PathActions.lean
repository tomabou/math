import FastLDMI.Blocking.Pipe.Scalar.MemoLink

/-! Scalar clock for stack operations and the three DFS actions. A production explicitly reads its tag, fields and the child success flag before allocating its continuation. -/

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

local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

local notation "Bk" => CacheBook I X K
local notation "Si" => Sides I
local notation "Fd" => ForkData I X K
local notation "Rp" => Reply I K
local notation "Pn" => Plan I K
local notation "Pk" => PacketLog I X K
local notation "St" => Stroke I X K
local notation "Pair" => Bk × Option Pn
local notation "Pick" => Bk × Rp
open Control
namespace Control
def fields (n : ℕ) := n*fetch1
def storeFields (n : ℕ) := n*store1
def formNode (n : ℕ) := store1 + fields n + storeFields n
def readNode (n : ℕ) := test1 + fields n
def produce (n : ℕ) := fields n + returnArgs n
def callWith (n : ℕ) := fields n + sendArgs n
def tokenRead (n : ℕ) := test1 + 2*fetch1 + readNode n
def lowerRead := test1 + 2*fetch1 + test1 + fetch1
def formPlan := formNode 4 + formNode 1
def backPath := test1 + fields 2 + produce 2
end Control

def viewPath (z : Pair) : PathLog.Outcome I X K :=
  (CacheBook.read w z.1,z.2)

def viewPick (z : Pick) : Choice I X K :=
  (CacheBook.read w z.1,z.2)

def pathReply (v : Bk) (e : X) : Rp → MM.Result (Pair)
  | .loss U =>
    let t := (linkCells w).run (v,e,e,U)
    ⟨(t.value,none),lowerRead + callWith 4 + t.cost + formNode 0 + produce 2⟩
  | .win p => ⟨(v,some p),lowerRead + formNode 1 + produce 2⟩

def pathResume (v : Bk) (a e : X) : MM.Result (Bk) :=
  let u := (materializeMask w).run (v,e)
  let t := (linkCells w).run (v,a,e,u.value)
  ⟨t.value,callWith 2 + u.cost + callWith 4 + t.cost + produce 1⟩

def pathRise (i : I) (v : Pair) : MM.Result (Pair) :=
  match v.2 with
  | none => ⟨v,backPath⟩
  | some p =>
    let a := w.plan.ord i
    let u := (materializeMask w).run (v.1,a)
    let q := Plan.add i (.put u.value w.live (v.1.1.val a) p)
    ⟨(v.1,some q),backPath + fields 3 + callWith 2 + u.cost + fields 4 + formPlan + formNode 1⟩

def pathJoin (a b e : X) (v : Pair) : MM.Result (Pair) :=
  match v.2 with
  | some _ => ⟨v,backPath⟩
  | none =>
    let u := (materializeMask w).run (v.1,e)
    let t := (linkCells w).run (v.1,a,b,u.value)
    ⟨(t.value,none),backPath + callWith 2 + u.cost + callWith 4 + t.cost + formNode 0⟩

def pathWrap (a : X) (v : Pair) : MM.Result (Pair) :=
  match v.2 with
  | none => ⟨v,backPath⟩
  | some p =>
    let u := (materializeMask w).run (v.1,a)
    let q := Plan.put u.value w.live (v.1.1.val a) p
    ⟨(v.1,some q),backPath + callWith 2 + u.cost + fields 4 + formNode 4 + formNode 1⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
