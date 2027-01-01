import FastLDMI.Movement.Width

/-! # The same scalar bound for choosing the epoch and its width -/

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

def nonnegative : Code ℤ ℕ := .positive (.var .here)

def below : Code (ℕ × ℤ) Bool :=
  .le (.positive (.var (.right .here))) (.add (.var (.left .here)) .one)

def stages : Code (ℕ × ℤ) ℕ :=
  .save (.test below (.positive (.var (.right .here))) (.add (.var (.left .here)) .one))

theorem below_exact (n : ℕ) (u : ℤ) :
    (run below (n,u)).Emits (decide (u ≤ (n+1 : ℕ))) 9 := by
  refine ⟨?_,rfl⟩
  change decide (u.toNat ≤ n+1) = _
  simp only [decide_eq_decide]
  omega

theorem nonnegative_exact (u : ℤ) : (run nonnegative u).Emits u.toNat 5 := ⟨rfl,rfl⟩

theorem stages_fits (n : ℕ) (u : ℤ) :
    (run stages (n,u)).value = Epoch.stages n u ∧
    (run stages (n,u)).events.length ≤ 16 := by
  by_cases h : u.toNat ≤ n+1
  · simp [stages,run,Evaluation.cond,below,Slot.get,Epoch.stages,h,min_eq_left h]
  · simp [stages,run,Evaluation.cond,below,Slot.get,Epoch.stages,h,
      min_eq_right (le_of_not_ge h)]

end
end FastLDMI.Movement
