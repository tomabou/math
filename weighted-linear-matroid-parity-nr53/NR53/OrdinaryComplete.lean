import NR53.OrdinaryRun
import NR53.FirstCode

/-! Uniform ordinary solver and the initial maximum tie. These
bounds concern the construction by bisection. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset
variable {F : Type} [Field F] [DecidableEq F] {x : State F}

variable {I : Type*}

def allUnits (x : Input F) : State F := (x,fun _ => false,fun _ => true)

omit [DecidableEq F] in
theorem units_valid (x : Input F) : Valid (allUnits x) := by
  change Completed x.matrix (x.decode (fun _ => false)) (singles (allUnits x))
  rw [show x.decode (fun _ => false) = ∅ by simp [Input.decode],
    show singles (allUnits x) = univ by ext; simp [singles,allUnits]]
  exact completed_empty _

end NR53.Ordinary
