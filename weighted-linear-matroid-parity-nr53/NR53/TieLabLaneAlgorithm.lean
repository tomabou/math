import NR53.TieLabLaneDispatch

/-! An input-uniform implementation for every positive survivor count. -/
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

variable (y : Trip F) (v : I → Trip F) (e : Guard.Kit F δ) (z : Solver F δ)

theorem pay_tick :
    Paced F (fun i => (v i).incoming) (fun i => display ((v i).tick e z))
      (fun i => (v i).lump e z) (fun i => (v i).delay z) := by
  have t := ((pay_branch v e).mono (fun i => (v i).min_time e z)).paced
    (fun i => (v i).delay z)
  apply Paced.split (tick_budget v e z) t
  · exact pay_tick_special (fun i : {i // (v i).branch = true} => v i.val) e z (fun i => i.property)
  exact pay_tick_common (fun i : {i // (v i).branch ≠ true} => v i.val) e z (fun i => i.property)

end NR53.Branched.Rescan.Outer
