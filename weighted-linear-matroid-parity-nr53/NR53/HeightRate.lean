import NR53.HeightFactor

/-! A common dimension-only budget for directory compilation on both sides of a numerical move. -/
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

def directoryTime (t : Trial F) : ℝ := t.unitArea * logFactor t.maxSpan

variable (v : Service k δ d) (e : 0 < δ)
include v e

end NR53.Branched.Rounds
