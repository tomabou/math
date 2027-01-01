import FastLDMI.Blocking.Pipe.Scalar.Palette

/-! Programs for opening a two-slot request and for continuing with its pending operand. -/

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

abbrev Entry (I K : Type) := (I → K) × (I → K) × I

def choosePivot : Program w 80 (fun j : Entry I K => Lane.pivoting j.1 j.2.1 j.2.2) := by
  let p := Program.arg w (Entry I K)
  refine (Program.cap (Program.branch (p.last.first.ri p.last.last).isZero p.first
    p.last.first) (by first | decide | simp only [Micro.Atom.time]; decide)).asFunction ?_
  intro j;simp [Lane.pivoting]

def chooseWait : Program w 80 (fun j : Entry I K => Lane.waiting j.1 j.2.1 j.2.2) := by
  let p := Program.arg w (Entry I K)
  refine (Program.cap (Program.branch (p.last.first.ri p.last.last).isZero p.last.first
    p.first) (by first | decide | simp only [Micro.Atom.time]; decide)).asFunction ?_
  intro j;simp [Lane.waiting]

def enter : Program w 650
    (fun j : (I → I) × Entry I K => Lane.start w.T j.1 j.2.1 j.2.2.1 j.2.2.2) := by
  let p := Program.arg w ((I → I) × Entry I K)
  let k := p.last.last.last
  let x := k.subRow (p.last.seq (choosePivot w)) (p.last.seq (chooseWait w))
  exact Program.cap (((Read.zeroBits w _).pair
    (x.pair ((p.first.color k).pair (p.first.ri k)))).on .lane) (by first | decide | simp only [Micro.Atom.time]; decide)

def proceed : Program w 450
    (fun j : Finset I × Entry I K => Lane.follow j.1 j.2.1 j.2.2.1 j.2.2.2) := by
  let p := Program.arg w (Finset I × Entry I K)
  let x := p.last.seq (choosePivot w)
  exact Program.cap (((Read.zeroBits w _).pair
    (x.pair (p.first.pair (p.first.pinAt p.last.last.last)))).on .lane) (by first | decide | simp only [Micro.Atom.time]; decide)

namespace Program
variable {w : Zone I X K}

def seats {f : P → Lane I K} (p : Program w n f) :=
  (p.on .lane_l).joinBits (p.on .lane_r)

def screen {f : P → Lane I K} (p : Program w n f) :=
  (p.on .lane_r).collapse (p.on .lane_x)

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
