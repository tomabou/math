import NR53.TieLabDigitRun
import NR53.SanderlingBuilt

/-! Instantiate all upper and lower search and repricing programs at the chosen exponent. -/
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

theorem search_kit (F : Type) [Field F] [DecidableEq F]
    (p : 0 < δ) (q : δ ≤ 1/2) : Nonempty (Guard.Kit F δ) := by
  obtain ⟨J⟩ := Phys.Uncut.issuer F
  obtain ⟨v⟩ := Phys.Uncut.Timeline.Track.Wide.numerical J p
  obtain ⟨e,_⟩ := Guard.kit p q 6 v
  exact ⟨e⟩

end NR53.Branched.Rescan.Outer
