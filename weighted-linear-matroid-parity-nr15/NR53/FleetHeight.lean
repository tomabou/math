import NR53.FleetCount
import NR53.ResetProgram
import NR53.CountReload

/-! Bounds on both individual heights and the number of branches after the interval-based algorithm has rebuilt its stacks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Finset Front Phys Refill
open Phys.Reader.Collect
variable {F : Type} [Field F] [DecidableEq F] {i j q : ℕ}

set_option maxHeartbeats 1000000

theorem resumed_count (y : Sheet F) :
    (rejoin (along y)).1.count ≤ (packedArchive y.1).1 :=
  Reduce.Peel.compared y.1.1.1.1.1.1 y.2.2 (initialArchive y.1)

theorem resumed_branches (y : Sheet F) : branches (resume y).1.1 ≤ (packedArchive y.1).1 :=
  (count_refresh (rejoin (along y))).trans (resumed_count y)

end NR53.Branched.Restart
