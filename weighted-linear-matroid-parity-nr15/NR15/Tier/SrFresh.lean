import NR15.Tier.SrOrder
import NR15.Tier.UdArchive
import NR15.Flag.GaugeSides

/-! After the selective repair, record the new paired coordinates,
the certified order, and the rebuilt archive. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Raise
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open Substitute.Pool Refill Phys.Uncut Phys.Uncut.Timeline.Track
open Phys.Reader.Collect.ByOwner NR15.Chart NR15.Flag.PairGauge
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p r h : ℕ}
  {ι : Type*} {T : ι → ℝ} {S : Selection r} {book : Layout p S n}
  {L : Prices r h} {c : Fin p → ℤ} {J V : Selection p}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ} {A : Mat F r p} {l : Answer}
  {solver : Sparse.Input F → Sparse.Stage F} {B : Batch F} {D : NR15.Chart.Marks F}

def Batch.changes (B : Batch F) (solver : Sparse.Input F → Sparse.Stage F) : Done F :=
  let y := Review.hot_output solver B.run
  ((Forest.board B.raw y.2.2,y.2.1),y.1)

def Batch.hot_revise (B : Batch F) (solver : Sparse.Input F → Sparse.Stage F)
    (l : Mem Bool) (D : NR15.Chart.Marks F) :=
  updated B.pairs B.input.1 l (Review.hot_output solver B.run).2.2 D

theorem Valid.hot_recorded [NeZero n] (t : Valid B book α q A c L J V l)
    (issuer : Issuer F) (g : HotSolves solver) (h : Recorded A J book B.start D) :
    Recorded A J book (B.changes solver).1 (B.hot_revise solver l.1 D) := by
  have u := t.prepared
  have m := u.hot_maps (solver:=solver)
  unfold Batch.hot_revise
  rw [t.count]
  exact Partitioned.hot_recorded (X₀:=B.start) (κ:=B.tape)
    (fees:=(Review.hot_output solver B.run).2.1) (u.hot_partitioned issuer g) issuer g
    m.1 m.2.1 m.2.2 t.archive t.holds t.twin t.raised
    (fun i w => ⟨t.same i w,u.hot_free issuer g i w⟩) h

theorem Valid.hot_finished [NeZero n] (t : Valid B book α q A c L J V l)
    (issuer : Issuer F) (g : HotSolves solver) :
    Finished B book A c L J l (B.changes solver) := by
  have u := t.prepared
  have m := u.hot_maps (solver:=solver)
  have v := Partitioned.hot_archived (X₀:=B.start) (κ:=B.tape)
    (fees:=(Review.hot_output solver B.run).2.1) (u.hot_partitioned issuer g) issuer g
    m.1 m.2.1 m.2.2 t.archive t.holds t.twin t.raised t.rates
    (fun i h => ⟨t.same i h,u.hot_free issuer g i h⟩)
  have w := u.hot_bounds issuer g
  rw [t.rows,u.width] at w
  refine ⟨v.1,v.2.1,?_,rfl,t.twin,u.hot_sound issuer g,w.1,w.2⟩
  intro i
  exact Int.ofNat_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans (v.2.2 i))


end NR53.Branched.Rescan.Renew.Raise

namespace NR53.Branched.Rescan.Renew.Feed
open Finset Matrix Skew Skew.Hubs Wedge Front Phys Ordinary Phase
open Repair.Actual Repair.Actual.Forest
open Restart Refill Postorder Postorder.Split Substitute.Pool
open Contacts.Remap Phys.Uncut Phys.Uncut.Timeline.Track
open NR15.Chart
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r} {w c : Fin p → ℤ} {L : Prices r h}
  {z : Depot F} {v : Addr} {l u : Answer} {x : Tableau F} {d₀ : Packing.IndexStack F}
  {old next : Mem Bool} {cap : ℕ} {Y₀ : Sheet F} {B₀ : Raise.Batch F} {a : Layout p S n}
  {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {out : Raise.Done F} {D₀ : NR15.Chart.Marks F}

theorem Entered.hot_tracks [NeZero n] (b : Entered Y₀ B₀ a A c L J V l)
    (issuer : Issuer F) (g : HotSolves solver) (h : Recorded A J a B₀.start D₀) :
    Tracks A J S (result Y₀ (B₀.changes solver)).1 (B₀.hot_revise solver l.1 D₀) := by
  obtain ⟨_,_,t,_⟩ := b.marked
  obtain ⟨f,e,_⟩ := b.point.seat
  apply tracks_result
  exact (t.hot_recorded issuer g h).locate (X:=receive Y₀ (B₀.changes solver)) (t.hot_finished issuer g).holds e

theorem Entered.hot_sides (b : Entered Y₀ B₀ a A c L J V l)
    (solver : Sparse.Input F → Sparse.Stage F)
    (h : Oriented J (sent Y₀).1.loc B₀.start) :
    Sides J (result Y₀ (B₀.changes solver)).1 := by
  obtain ⟨f,e,_⟩ := b.point.seat
  apply sides_result
  apply Locates.side (X:=receive Y₀ (B₀.changes solver)) e
  exact h

theorem Entered.hot_post [NeZero n] (b : Entered Y₀ B₀ a A c L J V l)
    (issuer : Issuer F) (g : HotSolves solver) :
    Posted A (B₀.newCost p c) L J S l Y₀ (B₀.changes solver) n B₀.rows := by
  obtain ⟨_,_,t,y⟩ := b.marked
  exact b.point.post (t.hot_finished issuer g) (t.prepared.hot_ordered issuer g b.first
    (Glue.ordered (x:=B₀.run.file) y (fun _ _ => rfl)))

end NR53.Branched.Rescan.Renew.Feed

