import NR53.TieLabDigitsState

/-! A digit advances by exactly one call of the integrated algorithm. -/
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

def trial (j : Phase.Pass F) : Phase.Trial F :=
  ⟨j,current ed j.1 j.2.val,(holds ed j.1 _ j.2.isLt.le).1,(holds ed j.1 _ j.2.isLt.le).2⟩

theorem first_digit (i : Active F) :
    current ed i 0 = Phase.seed (frame i 0) := by rw [current,carry]

theorem one_digit (j : Phase.Pass F) :
    current ed j.1 (j.2.val+1) = next (trial ed j) ed := by
  rw [current,carry,dite_eq_left j.2.isLt]
  rfl

end NR53.Branched.Rescan.Outer
