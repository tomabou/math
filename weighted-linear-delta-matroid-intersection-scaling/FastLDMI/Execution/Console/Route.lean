import FastLDMI.Execution.Console.Series

/-! # The activity list of a routed execution -/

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

open Envelope Reduction.Physical

variable {h : 0 < m} {k : Bank m (labels n x y) K}

def step {h : 0 < m} {n x y : ℕ} {k : Bank m (labels n x y) K} :
    CallTree.Bottom (Raw.package n x y h k) → Activity m (labels n x y) K
  | .reduction e => .one (.reduction e)
  | .scaling o => .one (.digit o)
  | .nested a => interface a

theorem step_ok (b : Book k) (z : CallTree.Bottom (Raw.package n x y h k)) :
    Covers b ((installed h k).bottom (v:=Raw.package n x y h k) z) ((step z).Run b h) := by
  cases z with
  | reduction e => exact simple_covers b (v:=.reduction e) rfl
  | scaling o => exact simple_covers b (v:=.digit o) rfl
  | nested a => exact interface_ok b a

theorem steps_ok (b : Book k) (f : List (CallTree.Bottom (Raw.package n x y h k))) :
    Pairing b h (f.map ((installed h k).bottom (v:=Raw.package n x y h k))) (f.map step) := by
  induction f with
  | nil => exact .nil
  | cons z _ ih => exact .cons (step_ok b z) ih

def activities (f : Forest (Raw.package n x y h k)) :=
  (leaves f).map step

theorem activities_ok (b : Book k) (f : Forest (Raw.package n x y h k)) :
    Pairing b h ((installed h k).pieces (v:=Raw.package n x y h k) f) (activities f) :=
  steps_ok b _

end
end FastLDMI.Console
