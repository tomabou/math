import FastLDMI.Blocking.Pipe.Scalar.Enter

/-! A split and a continuation with either a diagonal or a granted-column operand. Each branch carries its own read program. -/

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

variable (r : Program w 127 B)

def twoSeats : Program w 450
    (fun x : Finset I × I × Finset I × I => Lane.pair B x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let p := Program.arg w (Finset I × I × Finset I × I)
  let a := p.first
  let b := p.last.last.first
  let i := p.last.first
  let j := p.last.last.last
  let h := (a.pair ((i.seq r).pair (b.pair j))).on .lane
  let g := (b.pair ((j.seq r).pair (a.pair i))).on .lane
  refine (Program.cap (Program.branch (j.firstI i) h g)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [Lane.pair]

def splitLeft : Program w 1800 (fun x : (I → I) × Lane I K × I =>
    Lane.first w.T x.1 B x.2.1 x.2.2) := by
  let p := Program.arg w ((I → I) × Lane I K × I)
  let b := p.last.first
  let k := p.last.last
  let j := b.on .lane_j
  let row := j.seq r
  let v := p.first.color k
  let q := p.first.ri k
  let h := (v.pair (q.pair ((b.on .lane_r).pair j))).seq (twoSeats w r)
  let g := ((Read.zeroBits w _).pair ((k.subRow row b.screen).pair (v.pair q))).on .lane
  refine (Program.cap (Program.branch (row.ri k).isZero h g)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [Lane.first,Lane.screen]

def splitRight : Program w 1200 (fun x : Lane I K × I × Finset I =>
    Lane.second B x.1 x.2.1 x.2.2) := by
  let p := Program.arg w (Lane I K × I × Finset I)
  let b := p.first
  let k := p.last.first
  let v := p.last.last
  let row := (b.on .lane_j).seq r
  let t := v.pair (v.pinAt k)
  let h := ((b.on .lane_l).pair ((b.on .lane_x).pair t)).on .lane
  let g := ((b.on .lane_r).pair (row.pair t)).on .lane
  refine (Program.cap (Program.branch (row.ri k).isZero h g)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [Lane.second]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
