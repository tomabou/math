import NR53.TieLabDigitEnough

/-! Return the selected mask, its marks and the packed carry together. -/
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

theorem paid_next :
    Paced F Phase.Trial.input (fun i => next i ed) (totalFee ed) (lock ed) := by
  have a := fun i => enough i ed
  have y := budget_run ed
  have z := (paid_parts ed).thenPaid
    ((Tight.realize_cost.pull (fun i => parts i ed)).mono (fun i => (a i).emit))
  have c := Bundle.paid_pack (square_product F δ ed.e.pos) (by linarith [ed.e.pos])
    (x:=fun i => result i ed) (fun i => prepared i ed)
  exact y.snd.fst.fst.pair (y.fst.fst.pair (z.thenPaid (c.mono (fun i => (a i).pack))))

end NR53.Branched.Rescan.Outer
