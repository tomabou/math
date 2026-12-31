import NR53.TieLabDigitsPaid

/-! One scaling pass realizes the precise billed successor. -/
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

theorem paid_digit (p : δ ≤ ε) :
    Paced F (fun j : Phase.Pass F => (frame j.1 (j.2.val+1),current ed j.1 j.2.val))
      (fun j => current ed j.1 (j.2.val+1))
      (fun j => Phase.allowance ε (exponent ed) j.1)
      (fun j => laneCap j.1.val) :=
  ((cost_trial ed p).pull (trial ed)).congr (fun j => (one_digit ed j).symm)

end NR53.Branched.Rescan.Outer
