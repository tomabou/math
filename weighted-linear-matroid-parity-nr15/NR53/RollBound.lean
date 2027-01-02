import NR53.RollBasis
import NR53.JobCost
import NR53.RollEmitCost
import NR53.Package

/-! The last activation is a real insert step, not just a cost
query. Its cost is included with all preceding insertions. -/
set_option autoImplicit false
namespace NR53.Phys.Roll
open Matrix Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] {n : ℕ}

section
open Reprice Phase
variable [DecidableEq F] {x : Input F} {v : Mem Bool}
open Ordinary

section
variable {I : Type*}

abbrev Source (F : Type) := Input F × Mem Bool

structure Sound (b : Source F) : Prop where
  pos : 0 < b.1.rows
  best : BestBasis b.1.matrix b.1.weight (b.1.decode b.2)

variable {b : Source F}
namespace Sound
variable (q : Sound b)
include q

end Sound

def feed (b : Source F) : Feed F := ((b.1,b.1.pairs-1),b.2)
theorem feed_cost : Fixed F (feed (F := F)) :=
  (Fixed.var.fst.pair (Fixed.var.fst.fst.snd.dec (.num 1))).pair Fixed.var.snd

end

/-! Construct original-to-chart labels from the paid order and
the inverse enumeration, then copy a single entry per pair. -/
section
variable {I : Type*} {T : I → ℝ} {b : Source F}

abbrev ListInput (F : Type) := Source F × Roster × MapBack

end

end

/-! One execution from a complete optimal basis to a compact
certificate. Both the recovered file and its decoder are programs. -/
section
open Reprice Phase
variable [DecidableEq F] {x : Input F} {v : Mem Bool}
open Ordinary
variable {I : Type*} {T : I → ℝ} {b : Source F}

end

end NR53.Phys.Roll
