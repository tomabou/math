import FastLDMI.Movement.Threshold
import FastLDMI.Audit.ListingErase.Motion
import FastLDMI.ClosedActions.Sprint

/-! # The high update uses explicit scalar programs and stored action data -/

open LDMI
namespace FastLDMI.Movement
open Steps
noncomputable section

set_option maxHeartbeats 260000
set_option maxRecDepth 2600
set_option linter.unusedSectionVars false
variable {A B C D V W T I K : Type}
open Gliding
variable [DecidableEq W]
open Arbor Polar Motion
open Evaluation
variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K] [DecidableEq K]

open Global Global.Sprint

def sweep (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Work T I K W) := do
  let y ← Audit.ListingErase.interpret (runTwo t a v K) x
  ClosedActions.retouch v β y

theorem sweep_eq (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank) :
    sweep (K:=K) t a v β = Sprint.run t a v β := by
  funext x
  simp only [sweep,Sprint.run,ClosedActions.retouch_eq,Audit.ListingErase.interpret_eq]

open Pulse

def high (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (β : MM.Bank) (s : Sprint.Input T I K W) : Pulse (Sprint.Output T I K W) := do
  let f ← Pulse.fst s
  let p ← Pulse.snd s
  let G ← Pulse.fst p
  let δ ← Pulse.snd p
  let B ← ref f.tree
  let g ← ref f.grid
  let x ← ref f.live
  let q ← ref x.snap
  let U ← ref q.tree
  let y ← ref x.active
  let P ← ref f.chosen
  let r ← ref B.pos
  let w ← Pulse.join y P
  let u ← Pulse.join r w
  let j ← Pulse.join U u
  let z ← Pulse.join j G
  combine (sweep t a v β z) (Sweep.doubled a v B i δ g)

theorem high_eq (t : Axis T) (a : Axis W) (v : Axis (Axes T I)) (i : T)
    (β : MM.Bank) :
    high (K:=K) t a v i β = Sprint.execute t a v i β := by
  funext s
  simp only [high,Sprint.execute,sweep_eq]

end
end FastLDMI.Movement
