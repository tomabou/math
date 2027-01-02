import NR15.Flag.CommonFare
import NR15.Chart.Fee
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Common

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby

open NR53.Forest NR53.Phase NR15.Flag.StaticCost NR15.Run
open NR53.Snapshot NR53.Substitute.Pool NR15.Boundary
variable {F : Type} [Field F] [DecidableEq F] {n k m j : ℕ}
  {h : Pitch} {t : Stage F} {b : Port.Book F} {y : Bunch F}
  {J K : Selection t.pairs} {S₀ : Selection t.rows}
  {G : Locations t.rows (Ride.tree t b).1 (NR53.Forest.count (Ride.tree t b)+1)}
  {φ : Fin (NR53.Forest.count (Ride.tree t b)+1) → ℕ} 
  {clocks : Mem ℕ} {ι : Type*} {δ : ℝ}


variable {ts : ι → Stage F} {ys : ι → Bunch F} {hs : ι → Pitch}
  {ns ms Bs : ι → ℕ} {bs : ι → Port.Book F} {T : ι → ℝ}


set_option maxHeartbeats 1600000 in
theorem paced (Bs : ι → ℕ) (dt : 0 < δ)
    (c : ∀ i, Conditions (hs i) (ns i) (ts i) (bs i) (ms i))
    (ready : ∀ i, Ready (hs i) (ns i) (ts i) (ys i) (bs i) (ms i)) :
    Paced F (fun i => ((hs i).key,ns i,(ts i).task,ys i,bs i,ms i)) (fun i => run (hs i) (ns i) (ts i) (ys i) (bs i) (ms i)) (fun i => price δ (hs i) (Bs i)) (fun i => logFactor (hs i).N) := by
  have b : Budget (fun i => price δ (hs i) (Bs i)) := fun i => soap_one.trans ((c i).soap dt _)
  have f := paid_fare b (fun i => (c i).pairs dt _) hs ns ys bs ms
  have v := Paid.input (F:=F) (a:=(fun i => ((hs i).key,ns i,(ts i).task,ys i,bs i,ms i))) (T:=(fun i => price δ (hs i) (Bs i)))
  have q := v.snd.snd.fst
  have y := v.snd.snd.snd.fst
  have l := v.snd.snd.snd.snd.fst
  have file := fun i => (ready i).1
  have leave := fun i => (ready i).2
  have k := fun i => (c i).n_le
  have p := fun i => (c i).p_le
  have o := fun i => (c i).soap dt (Bs i)
  have a := fun i => (c i).budget dt (Bs i)
  have g := fun i => (c i).train dt (Bs i)
  have u := ((f.paced (fun i => logFactor (hs i).N)).seq (paced_train file k p dt o a g leave)).snd.snd
  have z := (f.paced (fun i => logFactor (hs i).N)).seq (paced_shift file k p dt o a g leave)
  have w := q.fst.fst.snd.pair (y.fst.snd.snd.fst.pair l.fst.fst)
  have feed := (w.fst.paced (fun i => logFactor (hs i).N)).pair ((w.snd.fst.paced _).pair
    ((w.snd.snd.paced _).pair (u.pair (l.snd.snd.snd.paced _))))
  have m₀ := feed.thenPaid (Chart.paid_adjusted _ b (fun i => (c i).pairs dt _))
  have dst := (z.snd.pair (y.fst.snd.paced _)).pair (y.snd.paced _)
  have record := (l.fst.paced _).pair (z.fst.fst.snd.snd.pair ((l.snd.snd.fst.paced _).pair m₀))
  have answer := dst.pair (record.pair z.fst.fst.fst)
  dsimp only [run,track,mix,ask,shiftBy,train,Stroke.after,prepared_job,Rail.arrival,
    NR53.Forest.request,Ride.tree] at answer ⊢
  exact answer

end NR15.Stairs.Common

