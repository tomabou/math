import FastLDMI.Blocking.Pipe.Scalar.CacheBook

/-! Primitive programs for expanding a mask, writing a fresh cell and admitting a packet. -/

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
def materializeMask : Program w 240 (fun p : Bk × X => CacheBook.hold w p.1 p.2) := by
  let q := Program.arg w (Bk × X)
  let a := (q.first.first.on .memo_key).rx q.last
  let l := q.first.last.rx a
  let r := (q.first.first.on .memo_mask).rx a
  let z := (Read.base w _).color (Program.right w (Bk × X) I)
  refine (Program.cap (Program.opt l r z) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro p;unfold CacheBook.hold CacheBook.mask;dsimp only [id_eq]
  all_goals cases p.1.2 (p.1.1.key p.2) <;> rfl

def newMemo : Program w 750 (fun p : Bk × X × (I → K) =>
    CacheBook.insert p.1 p.2.1 p.2.2) := by
  let q := Program.arg w (Bk × X × (I → K))
  let t := (q.first.first.pair q.last).seq (addCell w)
  let z := q.first.last.putX q.last.first (Program.no w _ I)
  exact Program.cap (t.pair z) (by decide)

def addMemo : Program w 850 (fun p : Bk × X × (I → K) =>
    CacheBook.admit p.1 p.2.1 p.2.2) := by
  let q := Program.arg w (Bk × X × (I → K))
  let v := (q.first.first.on .memo_used).mx q.last.first
  refine (Program.cap (Program.branch v q.first (newMemo w)) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro p;simp [CacheBook.admit]

def readPacket : Program w 1800 (fun p : Bk × Pt => CacheBook.receive p.1 p.2) := by
  let q := Program.arg w (Bk × Pt)
  let j := q.last
  let v := (q.first.pair ((j.on .packet_a).pair (j.on .packet_x))).seq (addMemo w)
  exact Program.cap ((v.pair ((j.on .packet_b).pair (j.on .packet_y))).seq
    (addMemo w)) (by decide)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
