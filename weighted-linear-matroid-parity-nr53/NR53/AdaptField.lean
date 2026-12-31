import NR53.RoundsBounds
import NR53.AdaptAux
import NR53.AdaptSlots
import NR53.HeightCycle

/-! Dimension bounds for the charged, post-move terminal table. The address and contact scans are independent of the tier and of the length of the history. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F} {a b j : ℕ}
variable {t : Trial F}
open NR53.Interval hiding stages

def baseExpense (y : Reading F) :=
  y.time + Packing.startTime y.plan + ((y.rows:ℝ)+y.pairs+1)

def supportExpense (δ : ℝ) (y : Reading F) :=
  Recovery.target δ (2*y.height+1) (12*(y.size+1))

end NR53.Branched.Rounds
