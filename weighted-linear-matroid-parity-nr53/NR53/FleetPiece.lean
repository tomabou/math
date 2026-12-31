import NR53.RapidNormalize
import NR53.ResetProgram
import NR53.QueryQuote
import NR53.LedgerInitialPay

/-! A round that passes one ordinary answer to the compressed exchange and keeps only the receipt and the new search structure. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Fleet
open Front Forest Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {M : I → ℕ}
  {live : I → Mem Bool} {T : I → ℝ}
open Packing Phys
open Recovery.Extract
variable {k : ℕ} {δ : ℝ} {d : Reader F} {z : I → Routine F}

abbrev Piece (F : Type) := Receipt F × Restart.Resumed F

end NR53.Branched.Fleet
