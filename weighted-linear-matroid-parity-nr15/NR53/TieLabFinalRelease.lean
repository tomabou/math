import NR53.TieLabFinalWork

/-! Rebuild the ordinary surface from the released package and ranges. -/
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

theorem released_program (d : 0 < δ) (v : I → Visit F)
    (j : ∀ i, Job (v i) e) (l : I → Ordinary.Answer)
    (B : I → Ledger.Restore.Input F) (D : ∀ i, Selection (v i).1.x.1.pairs)
    (h : ∀ i, Return (j i) (D i) (l i) (B i))
    (cuts : ∀ i, (B i).2.2.1.cuts.1 ≤ 256*(v i).1.u^12) :
    Paced F (fun i => ((v i).2.val.setting,l i,(B i).result))
      (fun i => Feed.thin (released (v i).1.x.1.pairs (l i) (B i)))
      (fun i => due δ (v i)) (fun i => delay (v i)) := by
  have q := ExitFile.program (fun i => ((v i).2.val.setting,l i,(B i).result))
    (fun i => (v i).1.N) 256 (fun i => (h i).raw (cuts i))
  exact (q.snd.mono (fun i => closing_cost d (v i))).cap
    (fun i => logFactor_mono (Nat.le_mul_of_pos_left _ (by decide)))

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
