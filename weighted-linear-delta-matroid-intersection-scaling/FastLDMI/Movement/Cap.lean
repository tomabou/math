import FastLDMI.Movement.Minimum

/-! # Taking the minimum or using the computed scale -/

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

def cap (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (F : Finset W) (q : W → Option ℕ)
    (a : I → ℤ) (p : I → Scaling.Mark) (d : T → ℤ) :=
  let x := minimum F q w.indices
  let y := scale i₀ t₀ a p d
  let z := run orDefault (x.value,y.value)
  (⟨z.value,[.load,.load,.load,.jump] ++ x.events ++
    [.jump,.store,.load,.load,.load,.load,.load,.jump] ++ y.events ++
    [.jump,.store] ++ z.events⟩ : Evaluation ℕ)

theorem cap_fits (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (F : Finset W) (q : W → Option ℕ)
    (a : I → ℤ) (p : I → Scaling.Mark) (d : T → ℤ) :
    Fits (cap w i₀ t₀ F q a p d) (Ruler.cap w i₀ t₀ F q a p d) := by
  obtain ⟨vx,tx⟩ := minimum_fits F q w.indices
  obtain ⟨vy,ty⟩ := scale_fits i₀ t₀ a p d
  have h := orDefault_run (minimum F q w.indices).value (scale i₀ t₀ a p d).value
  unfold Fits
  rw [cap,Ruler.cap]
  refine ⟨?_,?_⟩
  · dsimp only
    rw [h.1,vx,vy]
  · dsimp only
    rw [show Arms.Dag.steps _ = 20 from rfl]
    simp only [List.length_append,List.length_cons,List.length_nil,h.2]
    omega

end
end FastLDMI.Movement
