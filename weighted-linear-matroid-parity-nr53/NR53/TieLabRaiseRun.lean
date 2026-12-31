import NR53.TieLabRaiseBatch

/-! The same per-observation allowance covers the global matrix congruence. -/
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

structure Allowed (B : Batch F) : Prop where
  ready : Review.Ready B.run
  rows : B.run.rows = B.rows
  rawRows : Forest.rowCount B.raw = B.rows
  width : B.raw.1 = B.width

theorem Valid.allowed [NeZero n] (t : Valid B book α q A c L J V l) :
    Allowed B :=
  ⟨t.prepared.ready,t.rows,t.rowCount,t.direct.size.trans t.size.symm⟩

abbrev Batch.charge (B : Batch F) (E : ℕ) :=
  Review.cost E B.width B.rows B.cap + (B.pairs:ℝ)
abbrev Batch.delay (B : Batch F) := logFactor (Observed.allot B.width)

theorem Batch.min (B : Batch F) (E : ℕ) :
    1 ≤ B.charge E ∧ (B.pairs:ℝ) ≤ B.charge E := by
  have t : 1 ≤ Review.cost E B.width B.rows B.cap :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (Review.cost_room ..)
  exact ⟨t.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),
    le_add_of_nonneg_left (zero_le_one.trans t)⟩

theorem Allowed.price (v : Allowed B) (E : ℕ) :
    B.run.invoice E ≤ B.charge E := by
  rw [Review.Data.invoice,v.rows]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem Allowed.area (v : Allowed B) (E : ℕ) :
    Sparse.areaCost B.raw.1 (Forest.rowCount B.raw) ≤ B.charge E := by
  rw [v.width,v.rawRows]
  have t := Review.weight_nonneg E B.width B.cap
  unfold Batch.charge Sparse.areaCost Review.cost
  rw [← sub_nonneg]
  ring_nf
  positivity

/-! The charged scan, sparse local repairs and final raw-board update form one deterministic call. -/
theorem paid_run (a : ι → Batch F) (E : ℕ) :
    Paid F a (fun i => (a i).run) (fun i => (a i).charge E) := by
  let T := fun i => (a i).charge E
  have t : Budget T := fun i => ((a i).min E).1
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have y := (x.snd.fst.fst.pair x.fst.snd.fst).seq
    (paid_fill _ _ t (fun i => ((a i).min E).2))
  have w := Observed.pay_page x.fst.fst.fst x.fst.fst.snd y.fst x.snd.fst.fst.snd.snd.snd
    x.snd.snd.snd.fst t
  exact ((w.pair x.snd.snd.snd.snd).pair x.snd.snd.fst).pair
    ((x.snd.fst.snd.pair y.snd.fst).pair (y.snd.snd.pair x.fst.snd.snd))

theorem paced {a : ι → Batch F} (h : ∀ i, Allowed (a i))
    (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Solves solver) :
    Paced F a (fun i => (a i).done solver)
      (fun i => (a i).charge E) (fun i => (a i).delay) := by
  let T := fun i => (a i).charge E
  let Q := fun i => (a i).delay
  have y := ((paid_run a E).paced Q).seq
    ((Review.paced (fun i => (h i).ready) v d u g).mono (fun i => (h i).price E))
  have x := Paced.input (F:=F) (a:=a) (T:=T) (Q:=Q)
  have b := (x.snd.snd.fst.pair y.snd.snd).thenPaid
    ((paid_board _).mono (fun i => (h i).area E))
  exact (b.pair y.snd.fst).pair y.fst

end NR53.Branched.Rescan.Renew.Raise
