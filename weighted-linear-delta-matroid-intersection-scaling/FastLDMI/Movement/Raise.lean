import FastLDMI.Movement.Grid

/-! # The selected price update and the complete grid are returned together -/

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

theorem raiseAll_fits (w : Axis W) (t₀ : Axis T) (v : Axis (Axes T I))
    (seed : T) (β : MM.Bank) (x : Global.Scene T I K W × (W → ℕ)) :
    (raiseAll w t₀ v seed β x).within (Ruler.raiseAll w t₀ v seed β x) := by
  obtain ⟨f,cf⟩ := first_fits x.1.chosen x.2 w.indices
  obtain ⟨d,cd⟩ := twice_run (Ruler.first x.1.chosen x.2 w.indices).value
  obtain ⟨z,cz⟩ := launch_fits t₀ w v β x.1.tree x.1.live.snap x.1.live.active x.1.chosen
    (2*(Ruler.first x.1.chosen x.2 w.indices).value)
  obtain ⟨p,cp⟩ := grid_exact (K:=K) w v x.1.tree seed x.2 x.1.grid
  unfold Log.within
  rw [raiseAll,Ruler.raiseAll]
  dsimp only
  rw [f,d,z,p]
  refine ⟨rfl,?_⟩
  dsimp only [Log.bill] at cz cp ⊢
  rw [show Arms.Dag.steps _ = 100 from rfl]
  simp only [units_append,units_basic,List.length_append,List.length_cons,List.length_nil,
    firstArgs,raiseArgs,gridArgs,cp,cd]
  omega

end
end FastLDMI.Movement
