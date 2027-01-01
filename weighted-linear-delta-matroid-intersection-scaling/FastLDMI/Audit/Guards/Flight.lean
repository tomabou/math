import FastLDMI.Audit.Guards.Core
import FastLDMI.Window.Flight.Connect

/-! # The procedure calls used in the branches of FastLDMI.Gliding.Flight.runs -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Flight
open Patch Foil DTree Total Watch Ride Canopy
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
open Numeric.Dispatch
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]

def runsPath (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (k : ℕ) (c : ℤ) (d : ℕ) (x : Store V K) : Block (Output V K) :=
  let m := min d (v.len+1)
  let g : List Arms.Dag.Scalar := [
      .read,.jump,.read,.read,.read,.add,.jump,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.add,.add,.add,.read,.read,.read,
          .read,.read,.read,.read,.read,.write,.write,.write,.write,.write]
  .use (.matrix (bySize v β mate owner F t c m x)) fun a =>
    if a.1 = m ∧ m < d then
      .use (.matrix (runs v β mate owner F t k (c-m) (d-m) a.2.1)) fun z =>
      .finish (concat a z) g
    else .finish a g

theorem runs_charged (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (k : ℕ) (c : ℤ) (d : ℕ) (x : Store V K) :
    (runsPath v β mate owner F t k c d x).run = runs v β mate owner F t (k+1) c d x := by
  rw [runs,runsPath]
  simp only [Block.run,Action.reply,Action.time]
  split <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end Flight
end
end FastLDMI.Gliding
