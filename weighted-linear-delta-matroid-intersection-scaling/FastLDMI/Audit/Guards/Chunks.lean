import FastLDMI.Audit.Guards.Core
import FastLDMI.DTree.Chunks

/-! # The procedure calls used in the branches of FastLDMI.DTree.Match.chunks -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section
open Arms.Dag MM Blocking.Emit
namespace Match
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V K T : Type} [Field K] [DecidableEq K]

def chunksPath (u : List T) (l : List V) (f : Access T V K) (b fuel : ℕ)
    (w : List V) : Block (Option (Win T V)) :=
  .use (.matrix (cutAt b w)) fun i =>
  .use (.matrix (group u l f i.1)) fun j =>
    if i.2.isEmpty then .finish j [.read,.jump,.read,.read,.jump,.read,.read,.read,
          .read,.jump,.read,.read,.jump,.write]
    else .use (.matrix (chunks u l f b fuel i.2)) fun y =>
      .finish (prefer j y) [.read,.jump,.read,.read,.jump,
          .read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,.read,.read,
          .read,.jump,.read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.write]

theorem chunks_charged (u : List T) (l : List V) (f : Access T V K) (b fuel : ℕ)
    (w : List V) :
    (chunksPath u l f b fuel w).run = chunks u l f b (fuel+1) w := by
  rw [chunks,chunksPath]
  simp only [Block.run,Action.reply,Action.time]
  split <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end Match
end
end FastLDMI.DTree
