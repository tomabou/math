import FastLDMI.Movement.Compute

/-! # Combining the cap, trials, and writes at the returned distance -/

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

theorem compute_fits (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (a : I → ℤ) (p : I → Scaling.Mark) (d : T → ℤ)
    (F : Finset W) (q : W → Option ℕ) :
    (compute w i₀ t₀ v β B f t a p d F q).within
      (Ruler.compute w i₀ t₀ v β B f t a p d F q) := by
  obtain ⟨k,ck⟩ := cap_fits w i₀ t₀ F q a p d
  obtain ⟨j,cj⟩ := increase_exact v.len
  obtain ⟨r,cr⟩ := seek_fits _ _ (attempt_fits t₀ w v β B f t F)
    (Ruler.cap w i₀ t₀ F q a p d).value v.len (v.len+1) 1
  obtain ⟨z,cz⟩ := broadcast_exact w F
    (Ruler.seek (Ruler.attempt t₀ w v β B f t F) (Ruler.cap w i₀ t₀ F q a p d).value
      v.len (v.len+1) 1).value
  unfold Log.within
  rw [compute,Ruler.compute]
  dsimp only
  rw [k,j,r]
  refine ⟨z,?_⟩
  dsimp only [Log.bill] at cr ⊢
  rw [show Arms.Dag.steps _ = 80 from rfl]
  simp only [units_append,units_basic,List.length_append,List.length_cons,List.length_nil,
    capArgs,trialArgs,cz,cj]
  omega

end
end FastLDMI.Movement
