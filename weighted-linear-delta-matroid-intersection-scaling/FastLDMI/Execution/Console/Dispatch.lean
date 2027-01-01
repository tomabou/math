import FastLDMI.Execution.Console.Gate

/-! # Executing the driver at the resolved address

The service input and its address are known before evaluation. Its output
and the operand list come from the same driver derivation. -/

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

def Link.Fire : {A B : Type} → Link b A B → A → B → ProgramList b → Prop
  | _,_,.on z,x,y,l =>
    ∃ u, (Wires.compiled (atLabel b z)).Runs x y u ∧ l = Listing.emit b z u

theorem Link.single {d : Link b A B} {x : A} {y z : B} {l r : ProgramList b}
    (e : d.Fire x y l) (g : d.Fire x z r) : y = z ∧ l = r := by
  cases d with
  | on a =>
    obtain ⟨u,h,rfl⟩ := e
    obtain ⟨v,i,rfl⟩ := g
    obtain ⟨rfl,rfl⟩ := (Wires.implements (atLabel b a)).single h i
    exact ⟨rfl,rfl⟩

/-- The following task is for the comparison with the source semantics. -/
def Link.op : {A B : Type} → Link b A B → Scaling.Task A B
  | _,_,.on z => (atLabel b z).op

theorem permitted (b : Book p) (z : Listing.Label i) :
    Service p (atLabel b z).op := by
  cases z with
  | harvest => exact .harvest
  | rebuild => exact .rebuild
  | watch w => exact .watch w
  | batch w => exact .batch w
  | prepare w => exact .prepare w
  | sizes => exact .sizes
  | individual => exact .individual
  | trial z => exact .trial z
  | advance => exact .advance
  | high => exact .high
  | low z => exact .low z

end
end FastLDMI.Console
