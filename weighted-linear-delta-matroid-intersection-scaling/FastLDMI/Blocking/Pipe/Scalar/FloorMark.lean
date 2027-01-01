import FastLDMI.Blocking.Pipe.Scalar.OpenMark

/-! Capture a discarded empty leaf or a fresh screened row. The flat record reports its computed residue only on the active branch. -/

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
def collectScreen : Program w 1200 (fun q : Ta × Ln × X =>
    let x := q.2.1.screen
    if spot w.plan.row w.live x = none then none
    else some (q.1.spare.headD q.2.2,x)) := by
  let p := Program.arg w (Ta × Ln × X)
  let x := p.last.first.screen
  let g := (p.first.spare p.last.last).pair x
  refine (Program.cap (Program.branch (x.seq (consumeRow w)).off
    (Program.no w _ _) g.yes) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro x;simp [Lane.screen]

def collectFlat : Program w 4150 (fun p : LinkKey X I K =>
    flatOut w.plan w.live p.1 p.2.1 p.2.2) := by
  let p := Program.arg w (LinkKey X I K)
  let e := p.first.spare p.last.first
  let r := (e.pair ((deltaAt w).pair (slopeAt w).isZero)).yes
  refine (Program.cap (Program.branch ((deltaAt w).seq (consumeRow w)).off
    (Program.no w _ _) r) (by simp only [Micro.Atom.time];decide)).asFunction ?_
  intro z;simp [flatOut]

def screenMark (m : Ta) : Fa → MM.Result (List St)
  | .root _ => ⟨[.wipe none],test1+formNode 0+formNode 1+push1+produce 1⟩
  | .inner l a =>
    let t := (collectScreen w).run (m,l,a)
    match t.value with
    | none => ⟨[.empty],readNode 2+callWith 3+t.cost+test1+formNode 0+push1+produce 1⟩
    | some _ => ⟨[.wipe t.value],readNode 2+callWith 3+t.cost+test1+formNode 1+push1+produce 1⟩

theorem screenMark_value (m : Ta) (f : Fa) :
    (screenMark w m f).value = [wipeOut w.plan w.live m f] := by
  cases f with
  | root => rfl
  | inner l a =>
    simp only [screenMark,Program.value,wipeOut]
    by_cases h : spot w.plan.row w.live l.screen = none <;> simp [h]

theorem screenMark_cost (m : Ta) (f : Fa) : (screenMark w m f).cost ≤ 1300*w.size := by
  have p := w.positive
  cases f with
  | root => simp only [screenMark];scalar_charges
  | inner l a =>
    have k := (collectScreen w).run_time (m,l,a)
    simp only [screenMark];split <;> scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
