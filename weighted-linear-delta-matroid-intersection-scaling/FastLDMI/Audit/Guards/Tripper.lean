import FastLDMI.Audit.Guards.Core
import FastLDMI.Window.Epoch.Road

/-! # The procedure calls used in the branches of FastLDMI.Gliding.Epoch.tripper -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Epoch
open Cruise SpanRun Ride Transit Signal Load
open Tier.Sectional (remainder remainder_between)
open Canopy (cut Deep mem_cut)
open DTree (Index)
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
open Flight (Begin)
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

def tripperPath (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (r : H V → ℕ) (t : Finset V) (c u : ℤ) (d : ℕ) (j : ℤ) (y : Cab V K) : Block (ℤ × Cab V K) :=
  if j = u then .finish (j,y) [
      .read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.read,
          .write,.write]
  else
    .use (.matrix (Cab.audit v u₀ r t (c-j) y)) fun q =>
      if q.found then .finish (j,y) [
          .read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.add,.read,.jump,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]
      else
        .use (.matrix (Signal.settle v u₀ β h mate r t y q 1)) fun a =>
        .use (.matrix (post v u₀ mate t a.2 q.answer.mode (u-j-1) a.1)) fun f =>
        .use (.matrix (tripper v u₀ β h mate r t c u d (j+1+f.1) f.2)) fun z =>
        .finish z [
            .read,.jump,.read,.read,.jump,.read,.jump,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.add,.read,.jump,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.add,
          .add,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.add,.add,.read,.read,.read,.read,.write]

theorem tripper_charged (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (r : H V → ℕ) (t : Finset V) (c u : ℤ) (d : ℕ) (j : ℤ) (y : Cab V K) :
    (tripperPath v u₀ β h mate r t c u d j y).run = tripper v u₀ β h mate r t c u (d+1) j y := by
  rw [tripper,tripperPath]
  split <;> simp only [Block.run,Action.reply,Action.time]
  split <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end Epoch
end
end FastLDMI.Gliding
