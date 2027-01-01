import FastLDMI.Blocking.Pipe.Scalar.ReturnCode

/-! Closing the inner depth-first walk. The hook transfers a suspended pointer, including its tag, without evaluating the deferred row. -/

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

abbrev TieBack (I X K : Type) := X × X × Hook I X K
abbrev Resume (I X K : Type) := X × Option X × (I → K) × Hook I X K

def unwindHook : Program w 2100 (fun r : Pop I X K =>
    unwound r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) := by
  let D := Pop I X K
  let p := Program.arg w D
  let q := p.first
  let s := p.last.first
  let sk := p.last.last.first
  let e := p.last.last.last.first
  let z := (q.pair (s.pair ((Program.init w _).pair (Read.zeroBits w _)))).on .cur_swallow
  let u := (q.pair (s.pair (Read.zeroBits w _))).on .cur_confirm
  let a := Program.branch sk z u
  let T := TieBack I X K
  let x := Program.right w D T
  let t := (s.fst T).recordAt x.first x.last.first
  let r := (sk.fst T).pair ((e.fst T).pair x.last.last)
  let b := ((q.fst T).pair (t.pair r)).on .cur_pop
  let R := Resume I X K
  let y := Program.right w D R
  let v := (s.fst R).recordAt y.first (e.fst R)
  let h := (sk.fst R).pair ((e.fst R).pair y.last)
  let c := ((q.fst R).pair (v.pair h)).on .cur_walk
  let code := (a.fst Unit).matchPair (b.matchPair c)
  refine (Program.cap ((p.pair (p.last.last.last.last.view .hook)).seq code)
    (by decide)).asFunction ?_
  rintro ⟨q,s,sk,e,h⟩;cases h <;> rfl

def increment : Program w 60 (fun s : Ta => {s with child := s.child+1}) := by
  let p := Program.arg w Ta
  let r := ((p.on .tape_child).use .inc).pair (p.on .tape_spare)
  exact Program.cap (((p.on .tape_book).pair ((p.on .tape_listed).pair r)).on .tape)
    (by simp only [Micro.Atom.time];decide)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
