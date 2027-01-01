import FastLDMI.Blocking.Pipe.Scalar.BranchIn

/-! Pending marks for full-length arithmetic and directory references after a split. Only one field entry is needed to tell whether the multiplier vanishes. -/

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

def chargeBranch : Program w 480 (fun z : Branch I X K =>
    weight w.paid z.2.2 z.1.face) := by
  let p := Program.arg w (Branch I X K)
  let j := Program.right w (Branch I X K) Pt
  let k := p.last.last
  let a := Program.branch ((j.on .packet_y).ri (k.fst Pt)).isZero (Program.zero w _)
    ((j.on .packet_x).ri (k.fst Pt))
  let l := (Program.right w (Branch I X K) (Inner I X K)).first
  let i := k.fst (Inner I X K)
  let b := Program.branch ((l.on .lane_j).hard.ri i).isZero (Program.zero w _)
    (l.screen.ri i)
  refine (Program.cap (Program.cases ((p.first.on .task_face).view .face) a b)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;cases e : x.1.face <;> simp [weight,e,faceView,Sum.elim,Lane.screen]

def keysBranch : Program w 620 (fun z : Cl × Branch I X K =>
    branchBits w.paid z.1 z.2.2.1 z.2.2.2 z.2.1.face) := by
  let D := Cl × Branch I X K
  let p := Program.arg w D
  let m := p.last.last.first
  let j := Program.right w D Pt
  let a := ((p.first.fst Pt).pair ((m.fst Pt).spare (j.on .packet_a))).seq (warmCell w)
  let V := Inner I X K
  let l := Program.right w D V
  let t := ((l.first.on .lane_j).hard.ri (p.last.last.last.fst V)).isZero
  let y := (m.fst V).spare l.last
  let b := Program.branch t (p.first.fst V) (((p.first.fst V).pair y).seq (warmCell w))
  refine (Program.cap (Program.cases ((p.last.first.on .task_face).view .face) a b)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;cases e : x.2.1.face <;> simp [branchBits,e,faceView,Sum.elim]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
