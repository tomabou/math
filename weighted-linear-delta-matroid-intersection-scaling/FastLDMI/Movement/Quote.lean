import FastLDMI.Movement.ComputeFits
import FastLDMI.Window.Ruler.Task

/-! # Passing only array handles and scalar arguments to the trial computation -/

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
open Distance Numeric
variable [DecidableEq V]

/-- The first two projections put the scene and its live part in local
slots. Each remaining load passes a handle. -/
def quoteArgs : List Steps.Event :=
  [.load,.load,.store,.load,.load,.store,
   .load,.load,.load,.load,.load,
   .load,.load,.load,.load,.load,.load,.load,.load,
   .load,.load,.load,.load,.load,.load,.load,.load,.jump]

def quoteAll (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (x : Ruler.Input T I K W) : Log (Axes T I) T W K (W → ℕ) :=
  let c := x.1
  let l := c.live
  let z := compute w i₀ t₀ v β c.tree l.snap l.active c.digits l.marks l.price c.chosen x.2
  ⟨z.value,basic quoteArgs ++ z.path ++ basic [.jump,.store]⟩

theorem quoteAll_fits (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (x : Ruler.Input T I K W) :
    (quoteAll w i₀ t₀ v β x).within (Ruler.quoteAll w i₀ t₀ v β x) := by
  obtain ⟨z,g⟩ := compute_fits w i₀ t₀ v β x.1.tree x.1.live.snap x.1.live.active
    x.1.digits x.1.live.marks x.1.live.price x.1.chosen x.2
  rw [quoteAll,Ruler.quoteAll]
  refine ⟨z,?_⟩
  dsimp only [Log.bill] at g ⊢
  rw [show Arms.Dag.steps _ = 39 from rfl]
  simp only [units_append,units_basic,List.length_cons,List.length_nil,quoteArgs]
  omega

end
end FastLDMI.Movement
