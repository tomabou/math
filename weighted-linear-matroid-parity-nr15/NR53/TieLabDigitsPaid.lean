import NR53.TieLabDigitsDelay

/-! Use a single absolute coefficient for all valid trial inputs. -/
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

theorem cost_trial (p : δ ≤ ε) :
    Paced F Phase.Trial.input (fun i => next i ed)
      (fun i => Phase.allowance ε (exponent ed) i.source) (fun i => laneCap i.source.val) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (combined ed)
  apply (constant_delay (paid_next ed) (margin ed.z+1) (fun i => delay_bound i ed)).grow C
  intro i
  refine (fee_bound i ed).trans ?_
  exact mul_le_mul hC.le (allowance_larger p le_rfl i.source)
    ((Phase.budget F ed.e.pos _).nonneg _) (Nat.cast_nonneg _)

end NR53.Branched.Rescan.Outer
