import FastLDMI.Blocking.Pipe.Scalar.Updates

/-! Registering one name updates four tables. The admission test and the private-name allocation have separate branch costs. -/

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

def addCell : Program w 550 (fun q : Memo X I K × X × (I → K) =>
    q.1.add q.2.1 q.2.2) := by
  let p := Program.arg w (Memo X I K × X × (I → K))
  let m := p.first
  let a := p.last.first
  let u := (m.on .memo_used).setX a
  let x := (m.on .memo_val).putX a p.last.last
  let j := (m.on .memo_key).putX a a
  let z := (m.on .memo_mask).putX a (Read.zeroBits w _)
  exact Program.cap ((u.pair (x.pair (j.pair z))).on .memo) (by decide)

def admitCell : Program w 750
    (fun q : Ta × X × (I → K) => q.1.admit q.2.1 q.2.2) := by
  let p := Program.arg w (Ta × X × (I → K))
  let m := p.first.on .tape_book
  let v := (m.pair p.last).seq (addCell w)
  let rest := (p.first.on .tape_listed).pair ((p.first.on .tape_child).pair
    (p.first.on .tape_spare))
  refine (Program.cap (Program.branch ((m.on .memo_used).mx p.last.first) p.first
    ((v.pair rest).on .tape)) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [Tape.admit]

abbrev NewCell (X I K : Type) := ActiveTape X I K × X × List X × (I → K) × Bool

def writeCell : Program w 850 (fun q : NewCell X I K =>
    q.1.write q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  let p := Program.arg w (NewCell X I K)
  let m := p.first.on .tape_book
  let a := p.last.first
  let r := p.last.last
  let v := (m.pair (a.pair r.last.first)).seq (addCell w)
  let z := p.first.on .tape_listed
  let u := Program.branch r.last.last (z.setX a) z
  let y := (p.first.on .tape_child).pair r.first
  exact Program.cap ((v.pair (u.pair y)).on .tape) (by decide)

def admitBoth : Program w 1650
    (fun q : Ta × Pt => q.2.start q.1) := by
  let p := Program.arg w (Ta × Pt)
  let j := p.last
  let v := (p.first.pair ((j.on .packet_a).pair (j.on .packet_x))).seq (admitCell w)
  exact Program.cap ((v.pair ((j.on .packet_b).pair (j.on .packet_y))).seq
    (admitCell w)) (by decide)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
