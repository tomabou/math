import FastLDMI.Blocking.Pipe.Scalar.FloorCode

/-! Failure of the ordinary split is handled by a pivot coefficient and a row reduction. The nonzero test also determines a full-transform mark for the epoch mode. -/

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

def flatArg : Program w 100 (fun q : LinkKey X I K =>
    (w.plan.row.key,w.H,q.1.book.val q.2.1,q.1.book.val q.2.2)) := by
  let p := Program.arg w (LinkKey X I K)
  let a := p.first.valAt p.last.first
  let b := p.first.valAt p.last.last
  exact Program.cap ((Read.row w _).pair ((Read.suffix w _).pair (a.pair b)))
    (by simp only [Micro.Atom.time];decide)

def deltaAt : Program w 1130 (fun q : LinkKey X I K =>
    w.plan.delta q.1 q.2.1 q.2.2) :=
  Program.cap ((flatArg w).seq (.iLoop w 1000 (reduceCode K w.dia))) (by decide)

def slopeAt : Program w 930 (fun q : LinkKey X I K =>
    slope w.plan.row w.plan.H (q.1.book.val q.2.1) (q.1.book.val q.2.2)) :=
  Program.cap ((flatArg w).seq (.iLoop w 800 (slopeCode K w.dia))) (by decide)

def deltaLoad : Program w 4100 (fun q : LinkKey X I K =>
    w.plan.load q.1 q.2.1 q.2.2 (q.1.spare.headD q.2.1) q.1.spare.tail) := by
  let p := Program.arg w (LinkKey X I K)
  let a := p.first.spare p.last.first
  let v := p.first.saveAt a (deltaAt w) true
  let t := Program.right w (LinkKey X I K) Ta
  let b := t.recordAt (a.fst Ta) (p.last.last.fst Ta)
  let g := Program.branch ((slopeAt w).isZero.fst Ta) b t
  refine (Program.cap (v.bind g) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [Machine.load,tie]

def deltaKeys : Program w 2500 (fun q : Chosen I X K =>
    flatBits w.live w.plan q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let p := Program.arg w (Chosen I X K)
  let a := p.last.last.first
  let t := (p.first.pair (p.last.first.spare a)).seq (warmCell w)
  let g := t.pair (t.rx a).single
  let z := p.first.pair (Program.empty w _ (Option I))
  refine (Program.cap (Program.branch (p.last.seq ((deltaAt w).seq (consumeRow w))).off z g)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [flatBits]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
