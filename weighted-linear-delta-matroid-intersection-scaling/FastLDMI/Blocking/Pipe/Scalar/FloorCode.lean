import FastLDMI.Blocking.Pipe.Scalar.ChooseCode

/-! When the local tree bottoms out, the directory may be extended by one residual. Testing that residual reads one row-axis entry at each iteration. -/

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

def orientCode : Program w 1000 (fun q : Choose I X K =>
    orientB w.plan q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let p := Program.arg w (Choose I X K)
  let s := p.last.first
  let a := p.last.last.first
  let b := p.last.last.last
  let l := (p.first.pair (s.pair (b.pair a))).on .cur_flat
  refine (Program.cap (Program.branch ((s.valAt a).seq (consumeBlock w)).off l
    (p.on .cur_flat)) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [orientB]

abbrev Inner (I X K : Type) := Lane I K × X

def atBottom : Program w 4400
    (fun q : Start I X K => bottomB w.live w.plan q.1 q.2) := by
  let p := Program.arg w (Start I X K)
  let j := Program.right w (Start I X K) Pt
  let f := ((p.first.fst Pt).pair ((p.last.fst Pt).pair
    ((j.on .packet_a).pair (j.on .packet_b)))).seq (orientCode w)
  let D := Inner I X K
  let v := Program.right w (Start I X K) D
  let q := p.first.fst D
  let s := p.last.fst D
  let x := v.first.screen
  let e := s.spare v.last
  let a := (q.pair (s.pair (Read.zeroBits w _))).on .cur_confirm
  let b := (q.pair ((s.saveAt e x false).pair (e.pair (v.first.on .lane_j).ord))).seq
    (orientCode w)
  let h := Program.branch (x.seq (consumeRow w)).off a b
  refine (Program.cap (Program.cases ((p.first.on .task_face).view .face) f h)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x
  cases u : x.1.face <;> simp [bottomB,u,faceView,Sum.elim,Lane.screen]

def keysBottom : Program w 1300
    (fun q : Cl × Start I X K => bottomBits w.live q.1 w.plan q.2.1 q.2.2) := by
  let D := Cl × Start I X K
  let p := Program.arg w D
  let j := Inner I X K
  let v := Program.right w D j
  let t := p.first.fst j
  let n := ((p.last.last.fst j).spare v.last)
  let h := Program.branch (v.first.screen.seq (consumeRow w)).off t ((t.pair n).seq (warmCell w))
  refine (Program.cap (Program.cases ((p.last.first.on .task_face).view .face)
    (p.first.fst Pt) h) (by decide)).asFunction ?_
  intro x
  cases u : x.2.1.face <;> simp [bottomBits,u,faceView,Sum.elim,Lane.screen]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
