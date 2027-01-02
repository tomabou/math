import NR53.LapwingCollectShape
import NR53.FastProduct

/-! Execute the actual product, rank passes and table restoration on the paid return branch. -/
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

variable (v : I → Visit F) (j : ∀ i, Job (v i) e)
  (l : I → Ordinary.Answer) (B : I → Ledger.Restore.Input F)
  (D : ∀ i, Selection (v i).1.x.1.pairs)

theorem build_program (p : 0 < δ) (d : δ ≤ 1/2)
    (h : ∀ i, Packed (j i) (D i) (l i) (B i)) :
    Paced F B (fun i => (B i).result)
      (fun i => due δ (v i)) (fun i => delay (v i)) := by
  have f := Ledger.Restore.Input.pay (square_product F δ p) (by linarith : (2:ℝ) < 9/4+δ)
    B (fun i => (h i).granted.ready) (fun i => (h i).invoice p d)
  exact (f.paced _).grow 1000000000000 (fun i => package_price (v i) δ)

theorem completed_program (p : 0 < δ) (d : δ ≤ 1/2)
    (h : ∀ i, Packed (j i) (D i) (l i) (B i))
    (x : Paced F (fun i => (v i).2.val.desk) (fun i => (l i,B i))
      (fun i => (j i).B + due δ (v i)) (fun i => delay (v i))) :
    Paced F (fun i => (v i).2.val.desk)
      (fun i => Feed.thin (released (v i).1.x.1.pairs (l i) (B i)))
      (fun i => (j i).B + due δ (v i)) (fun i => delay (v i)) := by
  have w (i) : due δ (v i) ≤ (j i).B + due δ (v i) :=
    le_add_of_nonneg_left (zero_le_one.trans (j i).trip.funds)
  have g := x.snd.seq ((build_program v j l B D p d h).mono w)
  have r := released_program p v j l B D (fun i => (h i).toReturn) (fun i => (h i).cuts)
  have u := Paced.input (F:=F) (a:=fun i => (v i).2.val.desk)
    (T:=fun i => (j i).B + due δ (v i)) (Q:=fun i => delay (v i))
  exact (u.fst.fst.fst.fst.pair (x.fst.pair g)).seq (r.mono w)

end NR53.Branched.Rescan.Outer.MiddleRun.Quiet
