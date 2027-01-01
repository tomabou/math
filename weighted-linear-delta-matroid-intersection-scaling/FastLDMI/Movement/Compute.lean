import FastLDMI.Movement.Attempt
import FastLDMI.Movement.SeekFits
import FastLDMI.Movement.Broadcast

/-! # Closed invocation of the measured doubling procedure -/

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

/-- Eight inputs to the computation of the cap. -/
def capArgs : List Steps.Event :=
  [.load,.load,.load,.load,.load,.load,.load,.load,.jump]

/-- Save the cap and read the axis length. The remaining local variables
captured by the trial are the eight fixed arguments of `attempt`. -/
def trialArgs : List Steps.Event :=
  [.jump,.store,.load,.load,.load,.load,.load,.load,.load,.load,.load,.store]

def compute (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (a : I → ℤ) (p : I → Scaling.Mark) (d : T → ℤ)
    (F : Finset W) (q : W → Option ℕ) : Log (Axes T I) T W K (W → ℕ) :=
  let k := cap w i₀ t₀ F q a p d
  let j := run increase v.len
  let r := seek (attempt t₀ w v β B f t F) k.value v.len j.value 1
  let b := broadcast w F r.value
  ⟨b.value,basic (capArgs ++ k.events ++ trialArgs ++ j.events ++
    [.load,.load,.load,.literal,.jump]) ++ r.path ++
    basic ([.jump,.store,.load,.load,.load,.jump] ++ b.events ++ [.jump,.store])⟩

end
end FastLDMI.Movement
