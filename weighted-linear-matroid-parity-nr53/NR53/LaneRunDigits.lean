import NR53.LaneReload
import NR53.NeedleFile
import NR53.LaneStock
import NR53.SweepCommon
import NR53.SparsePressInvoice
import NR53.FleetSide
import NR53.OrientNew
import NR53.TerminalCompact
import NR53.HeightRate
import NR53.OrbitSlim
import NR53.TightRate
import NR53.DelayActive
import NR53.TightLimit

/-! Lift the one-digit algorithm to all scaling states of the original instance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.SweepDigits
open Finset Phase
variable {F : Type} [Field F] [DecidableEq F] {k : ℕ} {δ : ℝ} {d : Reader F}

def laneCap (x : Input F) : ℕ :=
  if h : 0 < x.rows ∧ 0 < x.pairs then 20*(1100001*logFactor (size ⟨x,h⟩)) else 2

end NR53.Branched.SweepDigits
