import FastLDMI.Movement.Loop
import FastLDMI.Window.Ruler.Spend

/-! # Writing one value or zero for every vertex -/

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

def broadcastOne (F : Finset W) (d : ℕ) (i : W) : Evaluation ℕ :=
  (run inside (F,i)).compose fun b =>
    Evaluation.cond ⟨b,[.load]⟩ (fun _ => ⟨d,[.load]⟩) (fun _ => ⟨0,[.literal]⟩)

def broadcast (w : Axis W) (F : Finset W) (d : ℕ) : Evaluation (W → ℕ) :=
  array w (broadcastOne F d)

theorem broadcast_exact (w : Axis W) (F : Finset W) (d : ℕ) :
    Exact (broadcast w F d) (Ruler.broadcast w F d) := by
  apply tab_exact
  intro i
  by_cases h : i ∈ F <;>
    simp [Exact,Emits,broadcastOne,compose,Evaluation.cond,run,inside,Slot.get,
      Pulse.bit,Pulse.test,Pulse.ref,h]

def increase : Code ℕ ℕ := .save (.add (.var .here) .one)

theorem increase_exact (n : ℕ) : (run increase n).Emits (n+1) 4 := ⟨rfl,rfl⟩

end
end FastLDMI.Movement
