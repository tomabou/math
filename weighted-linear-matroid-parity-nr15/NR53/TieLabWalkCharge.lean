import NR53.TieLabWalkEnd

/-! Aggregate the paid non-idle work and the remaining mask tests. -/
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

open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}
variable (v : Node x c u N) (e : Guard.Kit F δ) (z : Solver F δ)

def bound (u N : ℕ) := (constant e z + 10000000)*target e z u N

theorem Node.cost :
    v.paid e z (duration u) ≤ bound e z u N := by
  obtain ⟨b,w⟩ := v.prefix_record e z (duration u)
  have t := total_time e z v.scope v.origin w.path
  have a : x.1.rows+1 ≤ N := by have := v.scope.count;omega
  have q := idle_bound e z v.scope.positive a
  refine (le_add_of_nonneg_right (held_pos e z)).trans
    (w.payment.trans ((add_le_add t q).trans_eq ?_))
  rw [bound,add_mul]

end NR53.Branched.Rescan.Outer
