import FastLDMI.Audit.Guards.Core
import FastLDMI.Window.Ship.Packet

/-! # The procedure calls used in the branches of FastLDMI.Gliding.Ship.ask -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ship
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)
open Distance Numeric Numeric.Dispatch Ferry Recode Dock
open scoped Classical
open Shelf
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {T I W K : Type} [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K] [DecidableEq K]

def askPath (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
    (t : Finset T) (w : W) (r : ℕ) : Block (Option (Packet (Axes T I) K)) :=
  .use (.expr (Boxes.sector w₀ v₀ B D w)) fun c =>
  .use (.matrix (Boxes.form v₀ c)) fun b =>
    match b with
    | none => .finish none [.read,.read,.jump,.write]
    | some k =>
      .use (.matrix (launch k.ax β B w k.out k.into x t (2*r))) fun z =>
      .finish (some ⟨c,k,z⟩) [
      .read,.read,.read,.jump,.mul,.read,.read,.jump,.read,.read,
          .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
          .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
          .write,.write,.read,.read,.read,.jump,.read,.read,.read,.jump,
          .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
          .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
          .read,.read,.write,.write]

theorem ask_charged (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
    (t : Finset T) (w : W) (r : ℕ) :
    (askPath w₀ v₀ β B D x t w r).run = ask w₀ v₀ β B D x t w r := by
  rw [ask,askPath]
  simp only [Block.run,Action.reply,Action.time]
  cases (Boxes.form v₀ (Boxes.sector w₀ v₀ B D w).val).value <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end Ship
end
end FastLDMI.Gliding
