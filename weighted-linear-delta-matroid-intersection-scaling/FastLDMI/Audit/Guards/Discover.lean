import FastLDMI.Audit.Guards.Core
import FastLDMI.Window.Tourney.Inspect

/-! # The procedure calls used in the branches of FastLDMI.Gliding.Tourney.discover -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V : Type}

def discoverPath (g : V → V → Result ℤ) (test : V × V → Result Bool) (u : ℤ)
    (n : ℕ) (x : Heap V) : Block ℤ :=
  match peek x with
  | none => .finish u [
      .read,.jump,.read,.jump,.read,.read,.read,.jump,.jump,.write]
  | some r =>
    .use (.matrix (g r.1 r.2)) fun l =>
      if u ≤ l then .finish u [
        .read,.jump,.read,.jump,.read,.read,.read,.jump,.jump,.write,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]
      else
        .use (.matrix (test r)) fun q =>
          if q then .finish l [
            .read,.jump,.read,.jump,.read,.read,.read,.jump,.jump,.write,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]
          else
            .use (.matrix (pop g x)) fun h =>
            .use (.matrix (discover g test u n h)) fun y =>
            .finish y [
              .read,.jump,.read,.jump,.read,.read,.read,.jump,.jump,.write,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]

theorem discover_charged (g : V → V → Result ℤ) (test : V × V → Result Bool) (u : ℤ)
    (n : ℕ) (x : Heap V) :
    (discoverPath g test u n x).run = discover g test u (n+1) x := by
  rw [discover,discoverPath]
  cases g₀ : peek x with
  | none => rfl
  | some r =>
    simp only [Block.run,Action.reply,Action.time]
    by_cases h : u ≤ (g r.1 r.2).value
    · simp only [h,↓reduceIte,Block.run]
    · cases hq : (test r).value <;>
        simp only [h,hq,Bool.false_eq_true,↓reduceIte,Block.run,Action.reply,Action.time,Nat.add_assoc]

end Tourney
end
end FastLDMI.Gliding
