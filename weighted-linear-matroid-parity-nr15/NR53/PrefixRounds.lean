import NR53.PrefixRefill
import NR53.RapidSource
import NR53.RoundsData

/-! Regardless of the number of active transitions, every valid resulting pile carries the three cumulative sums for its own axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
open Restart
variable {j q N : ℕ} {s : State F}
open Phys.Bands
variable {z : Depot F} {t : Trial F}

open Front

theorem summed_after (y : Restart.Package F) : Summed (convert y).1 :=
  fun _ h => Refill.sums_towers y.1 h

end NR53.Branched.Rounds
