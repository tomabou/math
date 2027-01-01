import FastLDMI.Blocking.Pipe.Scalar.AccessB

/-! The orientation at the start of a subquery either ends immediately, requests a token, or launches a walk at replacement endpoints. -/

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

abbrev Choose (I X K : Type) := TaskB I X K × ActiveTape X I K × X × X
abbrev Chosen (I X K : Type) := (X → Option I) × ActiveTape X I K × X × X

def bypass : Program w 2600 (fun q : Choose I X K =>
    relayB w.plan q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let p := Program.arg w (Choose I X K)
  let s := p.last.first
  let a := p.last.last.first
  let b := p.last.last.last
  let v := s.replace a
  let e := s.replace b
  let h := (v.pair (e.pair (.make .hook_stop))).on .hook_tie
  let x := (s.valAt v).pair h
  let r := e.pair ((s.proxy a).pair x)
  exact Program.cap ((p.first.pair (s.pair ((Program.flag w _ true).pair r))).on .cur_walk)
    (by simp only [Micro.Atom.time];decide)

def choose : Program w 6600 (fun q : Choose I X K =>
    chooseB w.plan q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let p := Program.arg w (Choose I X K)
  let q := p.first
  let s := p.last.first
  let a := p.last.last.first
  let b := p.last.last.last
  let r := (q.pair s).on .cur_read
  let x := (q.pair (s.pair (b.pair a))).seq (bypass w)
  let v := Program.branch (s.proxy a).off r x
  let g := Program.branch (s.proxy b).off v (bypass w)
  let h := (q.pair (s.pair ((Program.init w _).pair (Read.zeroBits w _)))).on .cur_swallow
  refine (Program.cap (Program.branch ((s.keyAt a).index w.dex (s.keyAt b)) h g)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [chooseB,onExit]

def chooseKeys : Program w 2500 (fun q : Chosen I X K =>
    chosenBits w.plan q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let p := Program.arg w (Chosen I X K)
  let s := p.last.first
  let a := p.last.last.first
  let b := p.last.last.last
  let z := Program.empty w (Chosen I X K) (Option I)
  let x := (p.first.rx (s.replace b)).single
  let y := (p.first.rx (s.replace a)).single
  let g := Program.branch (s.proxy b).off (Program.branch (s.proxy a).off z x) y
  refine (Program.cap (Program.branch ((s.keyAt a).index w.dex (s.keyAt b)) z g)
    (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [chosenBits]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
