import NR53.LapwingDeskEntry
import NR53.LapwingFreightData
import NR53.RescanPaint

/-! The visibility and mismatch tests are loops of individual mask and owner lookups. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
  {b d : Board F}
  {X : Snapshot x.1.rows x.1.pairs x.2.1}
  {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Renew Period.Stock.Meter
variable {i : Call F}

variable {H : ℕ}
  {s t : Frame i} {j : ℕ}
open Wedge.Spin.Deferred.Ledger Hidden
variable {E : ℕ}
variable {Z W : Type} {v : I → Visit F} {src : I → Z} {middle : I → W}
open Restitch Phys Phys.Bands.Level
variable {a : I → Settings} {z : I → State F} {slots : I → Slim.Start F}
  {size : I → ℕ}

theorem paid_screen (b : Budget T₀) (p : ∀ i, ((a i).1.2:ℝ) ≤ T₀ i)
    (tbl : I → Tables) (z : I → State F) :
    Paid F (fun i => (Broad.before (a i) (z i),tbl i))
      (fun i => screen (a i) (z i) (tbl i)) T₀ := by
  let X := Feed.Plain F × Tables
  have h := Fixed.var (F:=F) (X:=X)
  have t := Fixed.var (F:=F) (X:=X × ℕ)
  have u := t.fst.fst
  have j := u.snd.snd.snd.snd.fst.get t.snd
  have g := (u.fst.snd.snd.snd.get t.snd).both (Hidden.fixed_virtual t.fst.snd j).neg
  exact h.fst.fst.fst.snd.payTab (.bit false) g _ b p

theorem paid_watch (b : Budget T₀) (p : ∀ i, ((a i).1.2:ℝ) ≤ T₀ i)
    (z : I → State F) :
    Paid F (fun i => Broad.before (a i) (z i)) (fun i => observeNow (a i) (z i)) T₀ ∧
    Paid F (fun i => Broad.before (a i) (z i)) (fun i => fresh (a i) (z i)) T₀ := by
  let w i := Broad.before (a i) (z i)
  have r := Feed.fixed_bare.paid w b
  exact ⟨r.seq (pay_observe (a:=a) b p (fun i => (Feed.bare (w i)).2)),
    r.seq (pay_fresh (a:=a) b p (fun i => (Feed.bare (w i)).2))⟩

theorem pay_mask (h : 0 < δ)
    (r : ∀ i, Room (a i) (z i) (size i)) (slots : I → Slim.Start F) :
    Paid F (fun i => Booking.original (a i) (z i) (slots i))
      (fun i => screened (a i) (z i)) (fun i => Shipment.baseFee δ (a i) (size i)) := by
  let x i := Booking.original (a i) (z i) (slots i)
  let t i := Shipment.baseFee δ (a i) (size i)
  have b : Budget t := fun i => Shipment.start_budget (r i) h
  have g := Paid.input (F:=F) (a:=x) (T:=t)
  have y := g.fst.fst
  have m := Shipment.old_tables (s₀:=slots) h r
  have f := (g.fst.pair m).seq (paid_screen (a:=a) b
    (fun i => (entry_floor h (r i)).2.2.2.trans (Shipment.cheap ..))
    (fun i => entryTables (a i) (z i)) z)
  exact y.fst.pair (y.snd.fst.pair (y.snd.snd.fst.pair f))

end NR53.Branched.Rescan.Outer.MiddleRun
