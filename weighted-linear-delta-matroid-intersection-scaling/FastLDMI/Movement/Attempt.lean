import FastLDMI.Movement.LaunchFits
import FastLDMI.Window.Ruler.Attempt

/-! # Launching a trial with doubled distance and reading half the signed answer -/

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

def twice : Code ℕ ℤ :=
  .mul .two (.signed (.var .here))

def half : Code ℤ ℕ :=
  .positive (.half (.var .here))

theorem twice_run (k : ℕ) : (run twice k).Emits (2*k) 4 := ⟨rfl,rfl⟩
theorem half_run (u : ℤ) : (run half u).Emits (u / 2).toNat 7 := ⟨rfl,rfl⟩

def attempt (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (F : Finset W) (k : ℕ) : Log (Axes T I) T W K ℕ :=
  let u := run twice k
  let a := launch t₀ w v β B f t F u.value
  let y := run half a.value.1
  ⟨y.value,basic (u.events ++ [.load,.load,.load,.load,.load,.load,.load,.load,.jump]) ++
    a.path ++ basic y.events⟩

theorem attempt_fits (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (F : Finset W) (k : ℕ) :
    (attempt t₀ w v β B f t F k).within (Ruler.attempt t₀ w v β B f t F k) := by
  obtain ⟨z,h⟩ := launch_fits t₀ w v β B f t F (2 * k)
  obtain ⟨g,j⟩ := twice_run k
  unfold Log.within
  rw [attempt,Ruler.attempt]
  dsimp only
  rw [g,z]
  refine ⟨rfl,?_⟩
  dsimp only [Log.bill] at h ⊢
  rw [show Arms.Dag.steps _ = 20 from rfl]
  simp only [units_append,units_basic,List.length_append,List.length_cons,List.length_nil,
    j,(half_run _).2]
  omega

end
end FastLDMI.Movement
