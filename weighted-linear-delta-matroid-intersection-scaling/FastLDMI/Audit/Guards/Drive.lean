import FastLDMI.Audit.Guards.Core
import FastLDMI.Window.Ride.Drive

/-! # The procedure calls used in the branches of FastLDMI.Gliding.Ride.drive -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Ride
open Patch Foil DTree Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

def drivePath (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (r : H V → ℕ) (t : Finset V) (d : ℕ) (c : ℤ) (y : Cab V K) : Block (ℕ × Cab V K) :=
  .use (.matrix (Cab.audit v u₀ r t c y)) fun j =>
    if j.found then .finish (0,y) [.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.jump,.read,.read,.write,.write,.write,.write]
    else
      .use (.matrix (commit v u₀ β h mate r t y j 1)) fun a =>
      .use (.matrix (drive v u₀ β h mate r t d (c-1) a)) fun z =>
      .finish (z.1+1,z.2) [
        .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .add,.add,.read,.read,.read,.add,.read,.write,.write,.write]

theorem drive_charged (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (r : H V → ℕ) (t : Finset V) (d : ℕ) (c : ℤ) (y : Cab V K) :
    (drivePath v u₀ β h mate r t d c y).run = drive v u₀ β h mate r t (d+1) c y := by
  rw [drive,drivePath]
  simp only [Block.run,Action.reply,Action.time]
  split <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end Ride
end
end FastLDMI.Gliding
