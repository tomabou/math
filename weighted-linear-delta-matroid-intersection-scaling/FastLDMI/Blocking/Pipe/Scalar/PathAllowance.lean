import FastLDMI.Blocking.Pipe.Scalar.PathValues

/-! Each DFS action is linear in the workspace width, including all cell forcing costs. -/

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
macro "scalar_charges" : tactic =>
  `(tactic| (simp only [Control.backPath,Control.formPlan,Control.lowerRead,Control.tokenRead,Control.callWith,Control.produce,Control.readNode,Control.formNode,Control.storeFields,Control.fields,Control.fetch1,Control.store1,Control.sendArgs,Control.returnArgs,Control.pass1,Control.test1,Control.push1,Control.arith1,Control.pair2];omega))

theorem pathReply_cost (v : Bk) (a : X) (r : Rp) :
    (pathReply w v a r).cost ≤ 1600*w.size := by
  have p := w.positive
  cases r with
  | win => simp only [pathReply];scalar_charges
  | loss U =>
    have y := (linkCells w).run_time (v,a,a,U)
    simp only [pathReply];scalar_charges

theorem pathResume_cost (v : Bk) (a b : X) :
    (pathResume w v a b).cost ≤ 1850*w.size := by
  have p := w.positive
  have q := (materializeMask w).run_time (v,b)
  have u := (linkCells w).run_time (v,a,b,((materializeMask w).run (v,b)).value)
  simp only [pathResume];scalar_charges

theorem pathRise_cost (i : I) (z : Pair) :
    (pathRise w i z).cost ≤ 320*w.size := by
  have p := w.positive
  have q := (materializeMask w).run_time (z.1,w.plan.ord i)
  unfold pathRise
  split <;> scalar_charges

theorem pathJoin_cost (a b e : X) (z : Pair) :
    (pathJoin w a b e z).cost ≤ 1850*w.size := by
  have p := w.positive
  have q := (materializeMask w).run_time (z.1,e)
  have u := (linkCells w).run_time (z.1,a,b,((materializeMask w).run (z.1,e)).value)
  unfold pathJoin
  split <;> scalar_charges

theorem pathWrap_cost (a : X) (z : Pair) :
    (pathWrap w a z).cost ≤ 320*w.size := by
  have p := w.positive
  have q := (materializeMask w).run_time (z.1,a)
  unfold pathWrap
  split <;> scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
