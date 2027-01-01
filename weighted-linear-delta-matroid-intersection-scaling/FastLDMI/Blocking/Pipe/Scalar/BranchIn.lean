import FastLDMI.Blocking.Pipe.Scalar.BranchOut

/-! An internal split reads only the granted pivot column and the current lane operand. The child name is a public ordinal or a new private reference. -/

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

def paidReader : Program w 127 w.paid := (Read.gated w).cap (by decide)

def enterInner (A : I → I → K) (T : Finset I) (c : Machine I X)
    (q : Tb) (s : Ta) (k : I) (l : Ln) (a : X) : Cu :=
  let j : Job I X K := ⟨l,a,∅,∅,.leaf⟩
  .start ⟨q.φ,Face.job (j.first A T c q.φ q.φ s k .leaf),
    .first q.face k (loanB A s l a k) q.tail⟩ (j.load A s k)

def tempName : Program w 220 (fun x : Inside I X K =>
    let j := x.2.1.j
    let k := x.1.2.2
    let φ := x.1.1.φ
    if w.paid j k = 0 then
      if j ≤ φ k then w.plan.ord (φ k) else w.plan.ord j
    else x.1.2.1.spare.headD x.2.2) := by
  let p := Program.arg w (Inside I X K)
  let j := p.last.first.on .lane_j
  let k := p.first.last.last
  let r := (p.first.first.on .task_φ).ri k
  let y := Program.branch (j.firstI r) r.ord j.ord
  let z := p.first.last.first.spare p.last.last
  refine (Program.cap (Program.branch (j.hard.ri k).isZero y z)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp

def tempLoad : Program w 1380 (fun x : Inside I X K =>
    let j : Job I X K := ⟨x.2.1,x.2.2,∅,∅,.leaf⟩
    j.load w.paid x.1.2.1 x.1.2.2) := by
  let p := Program.arg w (Inside I X K)
  let s := p.first.last.first
  let l := p.last.first
  let k := p.first.last.last
  let r := (l.on .lane_j).hard
  let m := s.saveAt (s.spare p.last.last) (k.subRow r l.screen) false
  refine (Program.cap (Program.branch (r.ri k).isZero s m)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [Job.load,Lane.screen]

def innerStep : Program w 3800 (fun x : Inside I X K =>
    enterInner w.paid w.T w.plan x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) := by
  let p := Program.arg w (Inside I X K)
  let q := p.first.first
  let φ := q.on .task_φ
  let k := p.first.last.last
  let l := (φ.pair (p.last.first.pair k)).seq (splitLeft w (paidReader w))
  let g := (l.pair (tempName w)).on .face_inner
  let t := ((q.on .task_face).pair (k.pair ((bookLoan w).pair
    (q.on .task_tail)))).on .trail_first
  let u := (φ.pair (g.pair t)).on .task
  exact Program.cap ((u.pair (tempLoad w)).on .cur_start) (by decide)

def goBranch : Program w 6500 (fun x : Branch I X K =>
    branchB w.paid w.T w.plan x.1 x.2.1 x.2.2) := by
  let p := Program.arg w (Branch I X K)
  refine (Program.cap (Program.cases ((p.first.on .task_face).view .face)
    (rootStep w) (innerStep w)) (by decide)).asFunction ?_
  intro x
  cases e : x.1.face <;>
    simp [branchB,enterInner,enterRoot,e,faceView,Sum.elim]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
