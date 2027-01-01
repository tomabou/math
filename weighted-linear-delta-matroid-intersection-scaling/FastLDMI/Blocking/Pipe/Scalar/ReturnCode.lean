import FastLDMI.Blocking.Pipe.Scalar.ChildCode

/-! Returning to a comparison parent. The continuation either closes a query, starts the pending child, or records the union and repays the temporary slot. -/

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

abbrev PendingFirst (I X K : Type) :=
  Face I X K × I × Option (X × X) × TrailB I X K
abbrev PendingSecond (I X K : Type) :=
  Face I X K × I × Option (X × X) × Finset I × TrailB I X K

def afterCode : Program w 8500 (fun r : ReturnB I X K =>
    afterB w.paid w.T w.plan r.1 r.2.1 r.2.2.2 r.2.2.1) := by
  let D := ReturnB I X K
  let p := Program.arg w D
  let φ := p.first
  let s := p.last.first
  let v := p.last.last.last
  let a := (((φ.pair v).seq (coalesce w)).pair s).on .cur_idle
  let F := PendingFirst I X K
  let r := Program.right w D F
  let k := r.last.first
  let M := v.fst F
  let x := ((φ.fst F).pair (k.pair (M.pair r.first))).seq (childCode w)
  let t := (r.first.pair (k.pair (r.last.last.first.pair
    (M.pair r.last.last.last)))).on .trail_second
  let q := ((φ.fst F).pair (x.pair t)).on .task
  let b := (q.pair (s.fst F)).on .cur_start
  let S := PendingSecond I X K
  let y := Program.right w D S
  let m := ((s.fst S).pair y.last.last.first).seq (repayCode w)
  let z := (y.last.last.last.first.joinBits (v.fst S)).setI y.last.first
  let g := ((φ.fst S).pair (y.first.pair y.last.last.last.last)).on .task
  let c := (g.pair (m.pair z)).on .cur_confirm
  let code := (a.fst Unit).matchPair (b.matchPair c)
  refine (Program.cap ((p.pair (p.last.last.first.view .trail)).seq code)
    (by decide)).asFunction ?_
  rintro ⟨φ,s,h,v⟩;cases h <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
