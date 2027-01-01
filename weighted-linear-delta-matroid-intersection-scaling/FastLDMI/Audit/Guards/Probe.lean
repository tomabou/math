import FastLDMI.Audit.Guards.Core
import FastLDMI.Arms.Finish.Probe

/-! # The procedure calls used in the branches of FastLDMI.Arms.Finish.probe -/

open LDMI Finset
open scoped symmDiff
namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section
open FastLDMI.ControlFlow

set_option maxHeartbeats 320000
set_option maxRecDepth 3000

variable {V K : Type} [Field K] [DecidableEq K]

def probePath (P : Pack V K) (x y : V) (l : List V) : Block (Option V) :=
  .use (.matrix (entry P.base x y P.patches)) fun e =>
    if e = 0 then
      .use (.matrix (probe P x l)) fun z => .finish z [.read,.jump,.read,.read,.read,.read,.read,.jump,
          .read,.jump,.read,.read,.read,.jump,.write]
    else .finish (some y) [.read,.jump,.read,.read,.read,.read,.read,.jump,
          .read,.jump,.read,.write]

theorem probe_charged (P : Pack V K) (x y : V) (l : List V) :
    (probePath P x y l).run = probe P x (y::l) := by
  rw [probe,probePath]
  simp only [Block.run,Action.reply,Action.time]
  split <;> simp only [Block.run,Action.reply,Action.time,Nat.add_assoc]

end
end FastLDMI.Arms.Finish
