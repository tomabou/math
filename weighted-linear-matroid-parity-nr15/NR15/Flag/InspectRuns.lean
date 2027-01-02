import NR15.Flag.Inspect

/-! A projection of repricing onto the bare physical interface, including
the new two-axis coefficients. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Inspect
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut NR53.Front
open NR53.Substitute.Pool NR53.Ordinary NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53.Branched.Rescan.Renew
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Mem Bool}
  {V : Selection t.pairs} {k n h : ℕ} {δ : ℝ}
  {solver : Sparse.Input F → Sparse.Stage F} {issuer : Issuer F}

open Restart Refill Timeline.Track

theorem paced_revise {a : I → Raise.Batch F} (l : I → Mem Bool) (D : I → Chart.Marks F)
    (h : ∀ i, Raise.Allowed (a i))
    (v : Wide.Service issuer δ (Wide.price δ 6) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Solves solver) :
    Paced F (fun i => (a i,l i,D i)) (fun i => (a i).revise solver (l i) (D i))
      (fun i => (a i).charge 6) (fun i => (a i).delay) := by
  let T := fun i => (a i).charge 6
  let Q := fun i => (a i).delay
  have y := ((Raise.paid_run a 6).paced Q).seq
    ((Review.paced (fun i => (h i).ready) v d u g).mono (fun i => (h i).price 6))
  have x := Paced.input (F:=F) (a:=fun i => (a i,l i,D i)) (T:=T) (Q:=Q)
  have b := x.fst.seq y
  have z := x.fst.fst.snd.fst.pair (x.fst.snd.fst.fst.fst.pair
    (x.snd.fst.pair (b.snd.snd.pair x.snd.snd)))
  exact z.thenPaid (PairGauge.paid_updated _ (fun i => ((a i).min 6).1)
    (fun i => ((a i).min 6).2))

end NR15.Flag.Inspect
