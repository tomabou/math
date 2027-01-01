import FastLDMI.Audit.Guards.Core
import FastLDMI.Window.Ruler.Seek

/-! # The procedure calls used in the branches of FastLDMI.Gliding.Ruler.seek -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ruler
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)
open Distance Numeric Numeric.Dispatch Ferry
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

def seekPath (ask : ℕ → Result ℕ) (k n f j : ℕ) : Block ℕ :=
  if k ≤ j ∨ n+1 ≤ j then
    .use (.matrix (ask k)) fun a => .finish a [
        .read,.jump,.read,.read,.jump,.jump,.read,.add,.read,.jump,
          .jump,.read,.read,.read,.read,.read,.read,.read,.read,.write]
  else
    .use (.matrix (ask j)) fun a =>
      if a < j then .finish a [
          .read,.jump,.read,.read,.jump,.jump,.read,.add,.read,.jump,
          .jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.jump,.jump,.read,.read,.read,.read,.read,.write]
      else .use (.matrix (seek ask k n f (j+j))) fun b => .finish b [
          .read,.jump,.read,.read,.jump,.jump,.read,.add,.read,.jump,
          .jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.jump,.jump,.read,.read,.read,.read,.read,.read,
          .add,.read,.read,.add,.read,.read,.read,.read,.read,.write]

theorem seek_charged (ask : ℕ → Result ℕ) (k n f j : ℕ) :
    (seekPath ask k n f j).run = seek ask k n (f+1) j := by
  rw [seek,seekPath]
  split <;> simp only [Block.run,Action.reply,Action.time]
  split <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end Ruler
end
end FastLDMI.Gliding
