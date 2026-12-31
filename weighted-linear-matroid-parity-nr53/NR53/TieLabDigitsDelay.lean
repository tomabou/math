import NR53.TieLabDigitsResult
import NR53.TieLabDigitTotal
import NR53.LaneReducedHeight

/-! The reserve for a history lookup is logarithmic in the original dimensions. -/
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

variable (t : Phase.Trial F) (ed : Edition F δ)
open SweepDigits (laneCap)
variable {ε : ℝ}

theorem delay_bound :
    lock ed t ≤ (margin ed.z+1)*laneCap t.source.val := by
  have a : far ed.z (span t) ≤ margin ed.z * Phase.size t.source :=
    (trial_bounds t ed.z).2.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  unfold lock pause
  rw [laneCap,dite_eq_left t.source.property]
  exact (logFactor_scale a).trans (Nat.mul_le_mul_left _ (by
    change logFactor (Phase.size t.source) ≤ 20*(1100001*logFactor (Phase.size t.source))
    omega))

end NR53.Branched.Rescan.Outer
