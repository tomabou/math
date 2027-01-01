import FastLDMI.Blocking.Pipe.Scalar.DeltaCode

/-! Launch a walk at the fresh name or close a zero residual. The completed branch records the two endpoints, then reinstates its parent continuation. -/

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

abbrev Launch (I X K : Type) :=
  TaskB I X K × ActiveTape X I K × Bool × Option X × X × X × Hook I X K

def launch : Program w 210 (fun z : Launch I X K =>
    launchB z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1
      z.2.2.2.2.2.2) := by
  let p := Program.arg w (Launch I X K)
  let s := p.last.first
  let r := p.last.last
  let v := r.last.last
  let t := v.on .hook_tie
  let g := v.last.first.pair (r.last.first.pair ((s.valAt v.first).pair t))
  exact Program.cap ((p.first.pair (s.pair (r.first.pair g))).on .cur_walk)
    (by simp only [Micro.Atom.time];decide)

def emitFlat : Program w 7600 (fun q : Flat I X K =>
    flatB w.live w.plan q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let p := Program.arg w (Flat I X K)
  let q := p.first
  let s := p.last.first
  let a := p.last.last.first
  let b := p.last.last.last
  let d := p.last.seq (deltaAt w)
  let t := p.last.seq (tieCode w)
  let l := (q.pair (t.pair (Read.zeroBits w _))).on .cur_confirm
  let m := p.last.seq (deltaLoad w)
  let h := (a.pair (b.pair (.make .hook_stop))).on .hook_tie
  let z := (Program.no w _ X).pair (a.pair ((s.spare a).pair h))
  let r := (q.pair (m.pair ((Program.flag w _ false).pair z))).seq (launch w)
  refine (Program.cap (Program.branch (d.seq (consumeRow w)).off l r) (by decide)).asFunction ?_
  intro x;simp [flatB]

def confirmCode : Program w 1100 (fun z : Confirm I X K =>
    Cursor.back z.1.φ (tie z.2.1 z.1.face.left (z.1.face.right w.plan)) z.1.tail z.2.2) := by
  let p := Program.arg w (Confirm I X K)
  let q := p.first
  let s := p.last.first.recordAt q.lhs q.rhs
  let e := (q.on .task_tail).pair p.last.last
  exact Program.cap (((q.on .task_φ).pair (s.pair e)).on .cur_back) (by decide)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
