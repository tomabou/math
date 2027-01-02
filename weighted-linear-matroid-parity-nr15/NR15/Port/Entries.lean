import NR15.Port.Ports
import NR15.Canopy.Trim
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}


def Monochrome (u : NR15.Port.Data F) := ∃ d, ∀ i : Fin u.1.2.2.1.width,
    u.1.2.1 i.val = true → u.1.2.2.1.board.2.1 i.val = decide (i.val < d)

structure Entries (F : Type) [Field F] [DecidableEq F] (δ : ℝ) extends Ports F δ where
  sorted : ∀ t x, Station.Trimmed t x (span t) →
    Canopy.Sorted (start t x).1.2.2.1.width (start t x).1.2.2.1.old
  monochrome : ∀ t x, Station.Trimmed t x (span t) → Monochrome (start t x)


end NR15.Port
