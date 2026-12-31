import NR53.TieLabOutputEdition

/-! Obtain a uniform search and an explicitly metered output loop for every positive exponent. -/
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

theorem solve_explicit {ε : ℝ} (h : 0 < ε)
    (middle : ∀ d : ℝ, 0 < d → d ≤ 1/2 → Nonempty (Solver F d)) :
    Flow.ExplicitGoal F ε := by
  let d : ℝ := min ε (1/2)
  have p : 0 < d := lt_min h (by norm_num)
  have k : d ≤ 1/2 := min_le_right _ _
  obtain ⟨z⟩ := middle d p k
  exact solver_printed z p k (min_le_left _ _)

end NR53.Branched.Rescan.Outer
