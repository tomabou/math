import FastLDMI.Execution.Console.Command

/-! # A request with its expected output at the interface to the controller

This data contains neither a duration nor an action implementation.
An activity can be accepted only if the corresponding fixed routine
produces the indicated result. -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Console
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000
set_option linter.unusedSectionVars false

variable {Γ Δ Θ A B C K : Type} {m i n x y : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}
local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "R" => Request T W

inductive Activity (m i : ℕ) (K : Type) where
  | one (u : Simple)
  | mount (z : CallTree.Launch m i K) (y : Raw.Page m i K)
  | tree (x : Raw.Page m i K) (y : Canopy (Fin m) (Fin i) K)
  | result (x : Raw.Page m i K) (y : Fin i → Bool)
  | command (t : HeapTree (Entry.Code.width m i) m) (x : Raw.Page m i K)
      (a : Request (Tips m i) (Fin m)) (y : Raw.Page m i K)

def Activity.Run (b : Book p) (h : 0 < m) : Activity m i K → ProgramList b → Prop
  | .one u,q => q = [.outer u]
  | .mount z y,q => (start h).Run b z y q
  | .tree x y,q => forest.Run b x y q
  | .result x y,q => bits.Run b x y q
  | .command t x a y,q => issue b t x a y q

theorem Activity.single {h : 0 < m} {a : Activity m i K} {q l : ProgramList b}
    (d : a.Run b h q) (e : a.Run b h l) : q = l := by
  cases a with
  | one => exact Eq.trans d (Eq.symm e)
  | mount | tree | result => exact (Routine.single d e).2
  | command => exact (issue_single d e).2

def interface {h : 0 < m} :
    Leaf (Raw.storage h p) (Raw.machine p) → Activity m i K
  | .entry (.field e) => .one (.control e)
  | .entry (.build e) => .one (.control e)
  | .entry (.forest x u) => .tree x u.result
  | .entry (.mount z u) => .mount z u.result
  | .engine (.instruction e) => .one (.control e)
  | .engine (.command c) => .command c.source.tree c.source.raw c.request c.result
  | .retrieval x u => .result x u.result
  | .finalOp o => .one (.digit o)
  | .field e => .one (.control e)

end
end FastLDMI.Console
