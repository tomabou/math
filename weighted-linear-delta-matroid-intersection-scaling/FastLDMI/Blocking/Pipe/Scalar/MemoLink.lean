import FastLDMI.Blocking.Pipe.Scalar.MemoCells

/-! A link performs two demand-driven mask expansions, a union scan and a relabeling sweep. -/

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
def linkCells : Program w 1550 (fun p : Bk × X × X × Finset I =>
    CacheBook.connect w p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let q := Program.arg w (Bk × X × X × Finset I)
  let a := q.last.first
  let b := q.last.last.first
  let t := q.last.last.last
  let m := q.first.first
  let k := m.on .memo_key
  let g := k.rx a
  let l := (q.first.pair a).seq (materializeMask w)
  let r := (q.first.pair b).seq (materializeMask w)
  let v := (m.on .memo_mask).putX g ((l.joinBits t).joinBits r)
  let x := (m.on .memo_val).pair ((k.joinGates a b).pair v)
  let y := ((m.on .memo_used).pair x).on .memo
  let z := q.first.last.putX g (Program.no w _ I)
  exact Program.cap (y.pair z) (by simp only [Micro.Atom.time];decide)

def unionCode : Program w 120
    (fun q : Finset I × Finset I => q.1 ∪ q.2) :=
  Program.cap (.iLoop w 100 (sharedCode K w.dia)) (by decide)

def clusterCode : Program w 450
    (fun p : (I → I) × Si × Finset I =>
      cluster w.T p.1 (p.2.1.1 ∪ p.2.2 ∪ p.2.1.2)) := by
  let q := Program.arg w ((I → I) × Si × Finset I)
  let v := (q.last.first.first.joinBits q.last.last).joinBits q.last.first.last
  exact Program.cap ((q.first.pair v).seq .closure) (by decide)

def maskCode : Program w 170
    (fun p : (I → I) × I => fiber w.T p.1 p.2) := by
  let q := Program.arg w ((I → I) × I)
  exact Program.cap (q.first.color q.last) (by decide)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
