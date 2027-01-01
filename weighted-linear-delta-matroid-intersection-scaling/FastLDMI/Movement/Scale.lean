import FastLDMI.Movement.Magnitude

/-! # Total weight, total price, and the final increment -/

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

def scale (i₀ : Axis I) (t₀ : Axis T) (a : I → ℤ) (p : I → Scaling.Mark) (d : T → ℤ) :=
  let x := weightSum i₀ a p
  let y := priceSum t₀ d
  let z := run plusOne (x.value,y.value)
  (⟨z.value,[.load,.load,.load,.jump] ++ x.events ++ [.jump,.store,.load,.load,.jump] ++
    y.events ++ [.jump,.store] ++ z.events⟩ : Evaluation ℕ)

theorem scale_fits (i₀ : Axis I) (t₀ : Axis T) (a : I → ℤ) (p : I → Scaling.Mark) (d : T → ℤ) :
    Fits (scale i₀ t₀ a p d) (Ruler.scale i₀ t₀ a p d) := by
  obtain ⟨vx,tx⟩ := weightSum_fits i₀ a p
  obtain ⟨vy,ty⟩ := priceSum_fits t₀ d
  have h := plusOne_run (weightSum i₀ a p).value (priceSum t₀ d).value
  unfold Fits
  rw [scale,Ruler.scale]
  refine ⟨?_,?_⟩
  · dsimp only
    rw [h.1,vx,vy]
  · dsimp only
    rw [show Arms.Dag.steps _ = 20 from rfl]
    simp only [List.length_append,List.length_cons,List.length_nil,h.2]
    omega

end
end FastLDMI.Movement
