import NR53.TieLabDigitInflate

/-! Bound every phase with a single constant depending only on the solvers. -/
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

def factor (e : Guard.Kit F δ) (z : Solver F δ) :=
  (constant e z+10000000)*magnify δ (margin z) (power e z)

theorem bound_phase :
    bound e z (root t) (span t) ≤ factor e z * allowance δ (power e z) t.source := by
  obtain ⟨a,b⟩ := trial_bounds t z
  rw [bound,target_phase,factor,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (phase_inflate e.pos (pow_pos (root_pos t) _) t.source a b)
    (add_nonneg (zero_le_one.trans (constant_positive e z)) (by norm_num))

end NR53.Branched.Rescan.Outer
