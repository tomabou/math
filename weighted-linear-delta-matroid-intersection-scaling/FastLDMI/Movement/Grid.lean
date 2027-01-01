import FastLDMI.Movement.Quote
import FastLDMI.Window.Ruler.Ground

/-! # The distance grid uses the metered sweep on the same data -/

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

def grid {K : Type} [Field K] [DecidableEq K] (w : Axis W) (v : Axis V) (B : Tree T W)
    (seed : T) (d : W → ℕ) (D : MatrixD V W) : Log V T W K (MatrixD V W) :=
  issue (.grid w v B seed d D)

theorem grid_exact (w : Axis W) (v : Axis V) (B : Tree T W)
    (seed : T) (d : W → ℕ) (D : MatrixD V W) :
    let y := grid (K:=K) w v B seed d D
    let z := Global.Sweep.doubled w v B seed d D
    y.value = z.val ∧ y.bill = z.time := by
  refine ⟨rfl,?_⟩
  dsimp only [grid]
  rw [issue_cost]
  rfl

def firstArgs : List Steps.Event :=
  [.load,.load,.store,.load,.load,.store,.load,.load,.load,.load,.load,.load,.jump]

def raiseArgs : List Steps.Event :=
  [.jump,.store,.load,.load,.load,.load,.load,.load,.load,.load,
   .load,.load,.load,.load,.load,.load,.load,.load,.jump]

def gridArgs : List Steps.Event :=
  [.jump,.store,.load,.load,.load,.load,.load,.load,.load,.load,.load,.jump]

def raiseAll (w : Axis W) (t₀ : Axis T) (v : Axis (Axes T I))
    (seed : T) (β : MM.Bank) (x : Global.Scene T I K W × (W → ℕ)) :
    Log (Axes T I) T W K (Global.Moved T I K W) :=
  let c := x.1
  let f := first c.chosen x.2 w.indices
  let d := run twice f.value
  let z := launch t₀ w v β c.tree c.live.snap c.live.active c.chosen d.value
  let p := grid (K:=K) w v c.tree seed x.2 c.grid
  ⟨(z.value.2,p.value),basic (firstArgs ++ f.events ++ d.events ++ raiseArgs) ++
    z.path ++ basic gridArgs ++ p.path ++
    basic [.jump,.store,.load,.load,.load,.store,.store]⟩

end
end FastLDMI.Movement
