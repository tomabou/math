import FastLDMI.Movement.Loop
import FastLDMI.Window.Stations.Sizes
import FastLDMI.ClosedActions.Call

/-! # The multiplication in the size test is a paid arithmetic instruction -/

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

/-- The last argument is the result register of the preceding sum.
The `Pulse.invoke` jump enters this test. The conditional branch itself
is charged explicitly in the event list. -/
def threshold (m n : ℕ) : Evaluation Bool :=
  let c := 128*m
  ⟨decide (c < n),[.literal,.load,.arithmetic,.compare,.branch]⟩

def choose (m n : ℕ) (l r : Unit → Pulse A) : Pulse A :=
  let g := threshold m n
  let p := if g.value then l () else r ()
  Pulse.invoke ⟨p.val,g.events.length+p.time⟩

theorem choose_eq (m n : ℕ) (l r : Unit → Pulse A) :
    choose m n l r =
      (do let a ← Pulse.lt (128*m) n
          Pulse.test a l r) := by
  apply ClosedActions.bill_injective
  apply congrArg₂ MM.Result.mk
  · rfl
  · simp only [ClosedActions.bill,choose,threshold,List.length_cons,List.length_nil,
      Pulse.invoke_time,Pulse.bind_time,Pulse.lt,Pulse.test]
    omega

open Distance Numeric

variable [DecidableEq V] [Fintype V]

def assess (w : Axis W) (v : Axis V) (u : Axis T) (m : ℕ)
    (B : Tree T W) (D : MatrixD V W) (l : Finset T) := do
  let n ← Pulse.sumOn u l (fun _ => Pulse.ref 1)
  choose m n (fun _ => do
    let s ← Stations.elements v
    Pulse.tab w (Stations.count w v B D s)) (fun _ => Pulse.tab w fun _ => Pulse.ref 0)

theorem assess_eq (w : Axis W) (v : Axis V) (u : Axis T) (m : ℕ)
    (B : Tree T W) (D : MatrixD V W) (l : Finset T) :
    assess w v u m B D l = Stations.assess w v u m B D l := by
  simp only [assess,choose_eq,Stations.assess]

end
end FastLDMI.Movement
