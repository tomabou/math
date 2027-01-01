import FastLDMI.Movement.Record
import FastLDMI.Window.Ruler.Seek

/-! # Three scalar tests for the doubling loop -/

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
variable [Fintype V]

def done (k n j : ℕ) : Evaluation Bool :=
  let a : Code (ℕ × ℕ) Bool := .le (.var (.left .here)) (.var (.right .here))
  let b : Code (ℕ × ℕ) Bool :=
    .le (.add (.var (.left .here)) .one) (.var (.right .here))
  (run a (k,j)).cond (fun _ => ⟨true,[.literal]⟩) (fun _ => run b (n,j))

def small : Code (ℕ × ℕ) Bool := .less (.var (.left .here)) (.var (.right .here))

def twiceNat : Code ℕ ℕ := .save (.add (.var .here) (.var .here))

theorem done_fits (k n j : ℕ) :
    (done k n j).value = decide (k ≤ j ∨ n+1 ≤ j) ∧
    (done k n j).events.length ≤ 9 := by
  by_cases h : k ≤ j <;> simp [done,run,Slot.get,Evaluation.cond,h]

theorem small_exact (a j : ℕ) : (run small (a,j)).Emits (decide (a < j)) 3 := ⟨rfl,rfl⟩
theorem twiceNat_exact (j : ℕ) : (run twiceNat j).Emits (j+j) 4 := ⟨rfl,rfl⟩

end
end FastLDMI.Movement
