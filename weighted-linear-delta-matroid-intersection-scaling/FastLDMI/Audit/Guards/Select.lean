import FastLDMI.Audit.Guards.Core
import FastLDMI.DTree.Select

/-! # The procedure calls used in the branches of FastLDMI.DTree.Split.choose -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section
open Arms.Dag MM Blocking.Emit
namespace Split
open Match
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V K I : Type} [Fintype V] [Field K] [DecidableEq I] [DecidableEq K] {g : V → I}

def choosePath (x : Split g) (u : Index I) (a : Heads g) (f : Access Bool V K) : Block (Heads g) :=
  .use (.matrix (x.scan f)) fun y =>
    match y with
    | none => .finish a [.read,.read,.jump,.read,.jump,.read,.write]
    | some k =>
      .use (.matrix (recover u a k.pairs)) fun z =>
      .finish z [.read,.read,.jump,.read,.jump,.read,.read,.read,
          .read,.jump,.write]

theorem choose_charged (x : Split g) (u : Index I) (a : Heads g) (f : Access Bool V K) :
    (choosePath x u a f).run = choose x u a f := by
  rw [choose,choosePath]
  simp only [Block.run,Action.reply,Action.time]
  cases (x.scan f).value <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end Split
end
end FastLDMI.DTree
