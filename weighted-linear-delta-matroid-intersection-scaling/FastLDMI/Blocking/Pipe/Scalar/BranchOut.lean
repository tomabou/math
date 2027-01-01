import FastLDMI.Blocking.Pipe.Scalar.FlatCode

/-! Opening a tree branch. The selected position determines both the local pivot and the ownership of the temporary slot. -/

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

abbrev RootStep (I X K : Type) := Branch I X K × Packet I X K
abbrev Inside (I X K : Type) := Branch I X K × Inner I X K

def residueAt : Program w 360 (fun q : Entry I K =>
    Lane.residue q.1 q.2.1 q.2.2) := by
  let k := (Program.arg w (Entry I K)).last.last
  exact Program.cap (k.subRow (choosePivot w) (chooseWait w)) (by decide)

def enterRoot (T : Finset I) (q : Tb) (s : Ta) (k : I) (j : Pt) : Cu :=
  let a := s.spare.headD j.a
  let b := if j.y k = 0 then j.b else j.a
  .start ⟨q.φ,.inner (Lane.start T q.φ j.x j.y k) a,
    .first q.face k (some (a,b)) q.tail⟩ (s.write a s.spare.tail (Lane.residue j.x j.y k) false)

def rootStep : Program w 2400 (fun x : RootStep I X K =>
    enterRoot w.T x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  let p := Program.arg w (RootStep I X K)
  let q := p.first.first
  let s := p.first.last.first
  let k := p.first.last.last
  let j := p.last
  let a := s.spare (j.on .packet_a)
  let b := Program.branch ((j.on .packet_y).ri k).isZero (j.on .packet_b) (j.on .packet_a)
  let v := (j.on .packet_x).pair ((j.on .packet_y).pair k)
  let m := s.saveAt a (v.seq (residueAt w)) false
  let l := ((q.on .task_φ).pair v).seq (enter w)
  let g := (l.pair a).on .face_inner
  let t := ((q.on .task_face).pair (k.pair ((a.pair b).yes.pair
    (q.on .task_tail)))).on .trail_first
  let u := ((q.on .task_φ).pair (g.pair t)).on .task
  refine (Program.cap ((u.pair m).on .cur_start)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [enterRoot]

def bookLoan : Program w 130 (fun x : Inside I X K =>
    loanB w.paid x.1.2.1 x.2.1 x.2.2 x.1.2.2) := by
  let p := Program.arg w (Inside I X K)
  let m := p.first.last.first
  let l := p.last.first
  let k := p.first.last.last
  let a := p.last.last
  let r := ((m.spare a).pair a).yes
  refine (Program.cap (Program.branch ((l.on .lane_j).hard.ri k).isZero
    (Program.no w _ _) r) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [loanB]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
