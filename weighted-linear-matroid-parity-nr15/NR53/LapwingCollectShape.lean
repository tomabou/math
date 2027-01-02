import NR53.LapwingLedgerBound
import NR53.TieLabFinalRelease
import NR53.TieLabFinalServe

/-! Expose the bounded script, the active labels and the numerical agreement of a recovered input. -/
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

structure Packed (j : Job a e) (D : Selection a.1.x.1.pairs) (l : Ordinary.Answer)
    (B : Ledger.Restore.Input F) : Prop extends Return j D l B where
  cuts : B.2.2.1.cuts.1 ≤ 256*a.1.u^12
  labels : B.1.size+B.1.pairs+B.1.rows ≤ 3*a.1.N

theorem Packed.invoice (q : Packed j D l B) (p : 0 < δ) (d : δ ≤ 1/2) :
    Ledger.Restore.Input.Invoice (9/4+δ) B (Pricing.ceiling δ a.1.u a.1.N) := by
  have w := q.span
  have r := a.1.mid.scope.reserve
  exact Pricing.invoice ⟨by omega,q.size,q.cuts⟩
    ⟨a.1.mid.scope.positive,a.1.mid.scope.total,p,d⟩ q.valid q.granted (by omega) q.labels

theorem package_price (a : Visit F) (δ : ℝ) :
    Pricing.ceiling δ a.1.u a.1.N ≤ (↑(1000000000000:ℕ):ℝ)*due δ a := by
  rw [Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (restoration_price ..) (by norm_num)

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
