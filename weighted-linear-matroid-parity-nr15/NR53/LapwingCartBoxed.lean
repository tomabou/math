import NR53.LapwingCartClock
import NR53.WideLabDischargeResult
import NR53.InitLabPeriodKinQuietJob
import NR53.LapwingLookLimit

/-! Hand the opening prices, tape sizes and elapsed time to the charged restoration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun.Quiet
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open Wedge Wedge.Spin Spin.Deferred
open scoped Classical symmDiff
open Renew Ledger.Restore
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {δ : ℝ} {E k : ℕ} {a : Visit F} {e : Stock.Engine F k δ}
  {D : Selection a.1.x.1.pairs} {l : Ordinary.Answer} {B : Ledger.Restore.Input F}
open Ledger.Restore.Pricing
variable {j : Job a e}

open Ledger.Masks
variable {solver : Code F (Blocks.Task F) IDs}

set_option maxHeartbeats 1400000 in
theorem Job.boxed (t : MiddleRun.Kit F δ E k) (j : Job a t.machine) :
    Ledger.Masks.Size (coldCart (j.cart t.solver)) a.1.u a.1.N δ ∧
      Ledger.Completed j.o a.1.x.1.matrix (markedCost a.1.c (Rescan.marked a.2.val.setting))
        j.y.price (coldCart (j.cart t.solver)) (j.y.result t.machine) a.1.u := by
  let : NeZero (width a.2.val.clean) := occupied a
  obtain ⟨step,rk,pins⟩ := j.cert.margins
  obtain ⟨clock,limit⟩ := j.panel_clock
  have low : 2 ≤ smallLimit a.2.val.setting := Nat.le_add_left _ _
  have h := a.2.property.toCoherent
  exact j.cert.archived.restore j.backing j.costs j.sums low
    (show smallLimit a.2.val.setting ≤ 4*a.1.u^4+2 from le_rfl)
    clock.le limit step rk pins t.reader.pos t.cover rfl (Period.mass_on_entry h.now h.room)

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
