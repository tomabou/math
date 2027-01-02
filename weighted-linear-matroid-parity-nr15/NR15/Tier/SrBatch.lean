import NR15.Tier.SrLegacy
import NR15.Tier.SrFresh

/-! Numerical interface of selective price repair. Both the archived
position and the new gauge marks are reconstructed from the actual
solver output. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Raise
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p r h d k : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {S : Selection r} {book : Layout p S n} {v : Addr} {X : Tableau F}
  {L : Prices r h} {c : Fin p → ℤ} {J Z Y V : Selection p}
  {α β : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {i j : Fin p} {x : Fin n} {b : Bool}
open Substitute.Pool Refill Phys.Uncut Phys.Uncut.Timeline.Track
variable {A : Mat F r p} {l : Answer} {w : Fin p → ℤ}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F} {δ : ℝ} {E : ℕ}
variable {B : Batch F}


variable {domain : Review.Data F → Prop} {fees : Review.Data F → ℕ → ℝ}
  {a : ι → Batch F}

def Batch.hot_charge (B : Batch F) (fees : Review.Data F → ℕ → ℝ) :=
  B.run.tariff (fees B.run) + (B.pairs:ℝ)

variable (nn : ∀ D j, 0 ≤ fees D j)

include nn

theorem Batch.hot_min (B : Batch F) :
    1 ≤ B.hot_charge fees ∧ (B.pairs:ℝ) ≤ B.hot_charge fees := by
  have t : 1 ≤ B.run.tariff (fees B.run) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (Review.Data.fee_room (nn B.run))
  exact ⟨t.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),
    le_add_of_nonneg_left (zero_le_one.trans t)⟩

theorem Allowed.hot_area (v : Allowed B) :
    Sparse.areaCost B.raw.1 (Forest.rowCount B.raw) ≤ B.hot_charge fees := by
  rw [v.width,v.rawRows]
  refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_
    (sum_nonneg fun i _ => nn B.run i)) (Nat.cast_nonneg _)
  rw [v.rows]
  have t := Review.weight_nonneg 0 B.width 0
  change Sparse.areaCost B.width B.rows ≤ Review.cost 0 B.width B.rows 0
  unfold Sparse.areaCost Review.cost
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem hot_paid_run (a : ι → Batch F) :
    Paid F a (fun i => (a i).run) (fun i => (a i).hot_charge fees) := by
  let T := fun i => (a i).hot_charge fees
  have t : Budget T := fun i => ((a i).hot_min nn).1
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have y := (x.snd.fst.fst.pair x.fst.snd.fst).seq
    (paid_fill _ _ t (fun i => ((a i).hot_min nn).2))
  have w := Observed.pay_page x.fst.fst.fst x.fst.fst.snd y.fst x.snd.fst.fst.snd.snd.snd
    x.snd.snd.snd.fst t
  exact ((w.pair x.snd.snd.snd.snd).pair x.snd.snd.fst).pair
    ((x.snd.fst.snd.pair y.snd.fst).pair (y.snd.snd.pair x.fst.snd.snd))

variable (iss : Issuer F) (g : HotSolves solver) (s : Review.ComponentPaced solver domain fees)
  (o : ∀ i, domain (a i).run) (ok : ∀ i, Allowed (a i))

include iss g s o ok

theorem hot_paced_run :
    Paced F a (fun i => Review.hot_output solver (a i).run)
      (fun i => (a i).hot_charge fees) (fun i => (a i).delay) := by
  apply ((hot_paid_run nn a).paced _).seq
  exact (Review.ComponentPaced.run iss g nn s o (fun i => (ok i).ready)).mono
    (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem hot_paced :
    Paced F a (fun i => (a i).changes solver)
      (fun i => (a i).hot_charge fees) (fun i => (a i).delay) := by
  let T := fun i => (a i).hot_charge fees
  let Q := fun i => (a i).delay
  have y := hot_paced_run nn iss g s o ok
  have x := Paced.input (F:=F) (a:=a) (T:=T) (Q:=Q)
  have b := (x.snd.snd.fst.pair y.snd.snd).thenPaid
    ((paid_board _).mono (fun i => (ok i).hot_area nn))
  exact (b.pair y.snd.fst).pair y.fst

theorem hot_paced_revise (l : ι → Mem Bool) (D : ι → NR15.Chart.Marks F) :
    Paced F (fun i => (a i,l i,D i)) (fun i => (a i).hot_revise solver (l i) (D i))
      (fun i => (a i).hot_charge fees) (fun i => (a i).delay) := by
  let T := fun i => (a i).hot_charge fees
  let Q := fun i => (a i).delay
  have y := hot_paced_run nn iss g s o ok
  have x := Paced.input (F:=F) (a:=fun i => (a i,l i,D i)) (T:=T) (Q:=Q)
  have b := x.fst.seq y
  have z := x.fst.fst.snd.fst.pair (x.fst.snd.fst.fst.fst.pair
    (x.snd.fst.pair (b.snd.snd.pair x.snd.snd)))
  exact z.thenPaid (NR15.Flag.PairGauge.paid_updated _ (fun i => ((a i).hot_min nn).1)
    (fun i => ((a i).hot_min nn).2))

end NR53.Branched.Rescan.Renew.Raise
