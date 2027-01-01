import FastLDMI.Blocking.Pipe.Scalar.FloorMark

/-! Collect the upper and inner branches of a split. -/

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
def topBits : Program w 750 (fun z : RootStep I X K =>
    let j := z.2
    let k := z.1.2.2
    ((z.1.2.1.spare.headD j.a,if j.y k = 0 then j.b else j.a),Lane.residue j.x j.y k)) := by
  let p := Program.arg w (RootStep I X K)
  let s := p.first.last.first
  let k := p.first.last.last
  let j := p.last
  let a := s.spare (j.on .packet_a)
  let b := Program.branch ((j.on .packet_y).ri k).isZero (j.on .packet_b) (j.on .packet_a)
  let v := (j.on .packet_x).pair ((j.on .packet_y).pair k)
  refine (Program.cap ((a.pair b).pair (v.seq (residueAt w)))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro z;simp

def sideBits : Program w 950 (fun z : Inside I X K =>
    let l := z.2.1
    let k := z.1.2.2
    let v := w.paid l.j
    (decide (v k = 0),decide (l.j ≤ z.1.1.φ k),
      loanB w.paid z.1.2.1 z.2.1 z.2.2 z.1.2.2,Lane.residue l.screen v k)) := by
  let p := Program.arg w (Inside I X K)
  let l := p.last.first
  let j := l.on .lane_j
  let k := p.first.last.last
  let r := (p.first.first.on .task_φ).ri k
  let v := l.screen.pair (j.hard.pair k)
  refine (Program.cap (((j.hard.ri k).isZero).pair
    ((j.firstI r).pair ((bookLoan w).pair (v.seq (residueAt w)))))
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro z;by_cases h : z.2.1.j ≤ z.1.1.φ z.1.2.2
  · simp [Lane.screen,h,not_lt.mpr h]
  · simp [Lane.screen,h,lt_of_not_ge h]

def splitMark (q : Tb) (m : Ta) (k : I) : Fa → MM.Result (List St)
  | .root j =>
    let t := (topBits w).run ((q,m,k),j)
    ⟨[.split ⟨k,.top,some t.value.1,t.value.2⟩],
      readNode 1+callWith 4+t.cost+fields 2+formNode 1+formNode 0+formNode 4+formNode 1+push1+produce 1⟩
  | .inner l a =>
    let t := (sideBits w).run ((q,m,k),l,a)
    let u := if t.value.1 then ForkKind.stay t.value.2.1 else .mix
    ⟨[.split ⟨k,u,t.value.2.2.1,t.value.2.2.2⟩],
      readNode 2+callWith 5+t.cost+fields 4+test1+formNode 1+formNode 4+formNode 1+push1+produce 1⟩

theorem splitMark_value (q : Tb) (m : Ta) (k : I) (f : Fa) :
    (splitMark w q m k f).value = [.split (splitOut q.φ w.paid m k f)] := by
  cases f with
  | root => rfl
  | inner l a =>
    by_cases h : w.paid l.j k = 0 <;> simp [splitMark,splitOut,sideData,loanB,h]

theorem splitMark_cost (q : Tb) (m : Ta) (k : I) (f : Fa) :
    (splitMark w q m k f).cost ≤ 1100*w.size := by
  have p := w.positive
  cases f with
  | root j =>
    have h := (topBits w).run_time ((q,m,k),j)
    simp only [splitMark];scalar_charges
  | inner l a =>
    have h := (sideBits w).run_time ((q,m,k),l,a)
    simp only [splitMark];scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
