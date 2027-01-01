import FastLDMI.Blocking.Pipe.Scalar.Access

/-! Linear-time bit set and provisional class operations, sharing the class closure with the recoloring routine. -/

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

def labelAt : Program w 250 (fun a : Finset I × I => pin a.1 a.2) := by
  let p := Program.arg w (Finset I × I)
  refine (Program.cap ((((Read.row w _).pair p.first).pair p.last).seq
    (.iLoop w 225 (pinCode K w.dia))) (by decide)).asFunction ?_
  exact fun a => firstOr_eq

def recolor : Program w 450
    (fun a : (I → I) × Finset I => repaint a.2 a.1) := by
  let p := Program.arg w ((I → I) × Finset I)
  refine (Program.cap ((((Read.row w _).pair p.last).pair p.first).seq
    (.iLoop w 400 (repaintCode K w.dia))) (by decide)).asFunction ?_
  exact fun a => fresh_eq

def coalesce : Program w 650
    (fun a : (I → I) × Finset I => over w.T a.1 a.2) := by
  let p := Program.arg w ((I → I) × Finset I)
  exact Program.cap ((p.first.pair .closure).seq (recolor w)) (by decide)

namespace Program
variable {w : Zone I X K}

def color {f : P → I → I} {g : P → I} (p : Program w n f) (q : Program w m g) :=
  ((Read.ordinary w P).pair (p.pair q)).seq (.iLoop w 140 (fiberCode K w.dia))

def pinAt {f : P → Finset I} {g : P → I} (p : Program w n f) (q : Program w m g) :=
  (p.pair q).seq (labelAt w)

def joinGates {f : P → X → X} {g h : P → X} (p : Program w n f)
    (q : Program w m g) (r : Program w t h) :=
  (p.pair (q.pair r)).seq (.xLoop w 150 (gateCode K w.dex))

def diffBits {f g : P → Finset I} (p : Program w n f) (q : Program w m g) :=
  (p.pair q).seq (.iLoop w 100 (omitCode K w.dia))

end Program

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
