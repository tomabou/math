import FastLDMI.Blocking.Pipe.Scalar.Marks

/-! The second subtree receives the already-computed support of its sibling. Forming its new class uses one marked scatter, two scans, and a representative search. -/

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

abbrev NewChild (I X K : Type) := (I → I) × I × Finset I × Face I X K

def childCode : Program w 6000 (fun z : NewChild I X K =>
    childB w.paid w.T w.plan z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let D := NewChild I X K
  let p := Program.arg w D
  let φ := p.first
  let k := p.last.first
  let U := p.last.last.first
  let V := (φ.pair U).seq .closure
  let seats := (Program.arg w (Lane I K)).seats
  let j := Program.right w D Pt
  let x := j.on .packet_x
  let y := j.on .packet_y
  let v := x.pair (y.pair (k.fst Pt))
  let b := ((φ.fst Pt).pair v).seq (enter w)
  let M := (b.seq seats).joinBits (V.fst Pt)
  let n := Program.branch (y.ri (k.fst Pt)).isZero (j.on .packet_a) (j.on .packet_b)
  let a := (((M.pair v).seq (proceed w)).pair n).on .face_inner
  let J := Inner I X K
  let l := (Program.right w D J).first
  let t := l.pair (k.fst J)
  let u := ((φ.fst J).pair t).seq (splitLeft w (paidReader w))
  let m := (u.seq seats).joinBits (V.fst J)
  let g := (l.pair ((k.fst J).pair m)).seq (splitRight w (paidReader w))
  let i := l.on .lane_j
  let r := Program.branch (i.hard.ri (k.fst J)).isZero (Program.right w D J).last i.ord
  let h := (g.pair r).on .face_inner
  refine (Program.cap (Program.cases (p.last.last.last.view .face) a h)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  rintro ⟨φ,k,U,f⟩
  cases f <;> simp [childB,faceView,Sum.elim,Lane.Seats]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
