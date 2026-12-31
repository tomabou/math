import NR53.TieLabDigitDirectory

/-! Turn the iteration estimate into the phase price at the enlarged dimensions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}

variable (t : Phase.Trial F)
    (e : Guard.Kit F δ) (z : Solver F δ)

open Period.Stock

def power (e : Guard.Kit F δ) (z : Solver F δ) := logs e z+2+2
def margin (z : Solver F δ) := z.H*(4*1100000)

theorem target_phase :
    target e z u N = Route.phaseTime δ (u^12) (far z N) *
      (logFactor (far z N):ℝ)^(logs e z+2) := by
  rw [target,← price_power,Meter.phase_units]

theorem trial_bounds :
    root t^12 ≤ margin z*t.source.val.rows ∧
      far z (span t) ≤ margin z*Phase.width t.source := by
  have m : 4*1100000 ≤ margin z := Nat.le_mul_of_pos_left _ z.space
  refine ⟨(root_le t).trans ?_,?_⟩
  · refine (Nat.mul_le_mul_left 4 t.original_size.1).trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ m
  unfold span margin far
  rw [mul_assoc z.H,mul_assoc 4]
  exact Nat.mul_le_mul_left z.H (Nat.mul_le_mul_left _ t.original_size.2)

end NR53.Branched.Rescan.Outer
