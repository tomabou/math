import FastLDMI.Audit.Guards.Core
import FastLDMI.Window.Boxes.Form

/-! # The procedure calls used in the branches of FastLDMI.Gliding.Boxes.form -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Boxes
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)
open Distance Numeric Numeric.Dispatch Ferry
open Recode
open DTree (Index)
open Pulse hiding steps
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V : Type} [DecidableEq V]

/-- Attach the equality of lengths as an erased proof after counting. -/
def checkedNumber {U : Type} (m : Index U) : Result {n // n = m.len} :=
  let z := number m
  ⟨⟨z.value,number_len m⟩,z.cost⟩

def formPath (v : Axis V) (C : Finset V) : Block (Option (Box V)) :=
  .use (.matrix (collect v C)) fun m =>
  .use (.matrix (checkedNumber m)) fun d =>
    if h : 0 < d.val then
      .use (.matrix (Index.axisCode m)) fun e =>
      .use (.matrix (build v e (by rw [← d.property];exact h))) fun y =>
      .finish (some y) [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
          .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
          .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
          .write,.write]
    else .finish none [.read,.read,.jump,.write]

theorem form_charged (v : Axis V) (C : Finset V) :
    (formPath v C).run = form v C := by
  rw [formPath,form]
  simp only [checkedNumber,Block.run,Action.time,Action.reply]
  split <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end Boxes
end
end FastLDMI.Gliding
