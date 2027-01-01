import FastLDMI.Blocking.Pipe.Scalar.PacketLoop

/-! Recovering the actual direction of a proxy query from equality and presence bits. All candidate searches use the charged proxy program. -/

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
variable {v m₀ : Bk} {r : Rp} {z : Pair} {j : Pick} {d₀ : PathLog I X K}
    {fl : FlatLog I X K} {job : DuelLog I X K} {p₀ : Pk} {s : Si} {g₀ : Fd}
abbrev OpeningBits (X : Type) := X × X × Bool × Bool × Bool × X × X

def openingBits (q : Tb) (m : Ta) : OpeningBits X :=
  let a := q.face.left
  let b := q.face.right w.plan
  (a,b,decide (m.book.key a = m.book.key b),decide (w.plan.proxy m b = none),
    decide (w.plan.proxy m a = none),w.plan.replace m a,w.plan.replace m b)

def collectOpening : Program w 3600 (fun z : Tb × Ta => openingBits w z.1 z.2) := by
  let p := Program.arg w (Tb × Ta)
  let s := p.last
  let a := p.first.lhs
  let b := p.first.rhs
  let k := (s.keyAt a).index w.dex (s.keyAt b)
  let r := (s.replace a).pair (s.replace b)
  let z := (s.proxy b).off.pair ((s.proxy a).off.pair r)
  refine (Program.cap (a.pair (b.pair (k.pair z)))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [openingBits]

def startMessage (t : OpeningBits X) : St :=
  let (a,b,k,r,l,i,j) := t
  .beginAt a b (if k then .same else
    if r then (if l then .clear else .proxy b a j i) else .proxy a b i j)

def startMark (q : Tb) (m : Ta) : MM.Result (List St) :=
  let t := (collectOpening w).run (q,m)
  ⟨[startMessage t.value],callWith 2+t.cost+fields 7+3*test1+
    formNode 4+formNode 3+push1+produce 1⟩

theorem startMark_value (q : Tb) (m : Ta) :
    (startMark w q m).value = [.beginAt q.face.left (q.face.right w.plan)
      (opening w.plan m q.face.left (q.face.right w.plan))] := by
  simp [startMark,startMessage,opening,openingBits]

theorem startMark_cost (q : Tb) (m : Ta) :
    (startMark w q m).cost ≤ 3700*w.size := by
  have p := w.positive
  have h := (collectOpening w).run_time (q,m)
  simp only [startMark];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
