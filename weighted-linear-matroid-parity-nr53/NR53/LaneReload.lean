import NR53.SweepRun
import NR53.RoundsExact
import NR53.FleetHeight
import NR53.QuotaSource
import NR53.CountBounds
import NR53.ArchiveTail

/-! Depth and empty tails in the two successive reconstructions of the actual sweep. Bounds hold at every index, including unused axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds.Sweep
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F}
variable {j : ℕ} {u : ℕ} {v : Grid F}
  {A : I → Launch.Task F} {S : I → State F} {B : I → ℕ} {V : I → Grid F}
  {C : ∀ i, Fin (A i).1.pairs → ℤ}
variable {b : ℕ} {Z : I → State F × Phys.Uncut.RankedGrid F} {z : State F × Phys.Uncut.RankedGrid F} {T : I → ℝ}

open Front Front.Archive Phys.Uncut
variable {M : ℕ} {t : Trial F}

theorem vacant_after (y : Sheet F) (i : ℕ) :
    ClearTail ((Restart.resume y).1.1.2 i) :=
  (file_towers (Restart.rejoin (Restart.along y)).1 i).1

end NR53.Branched.Rounds.Sweep
