import NR53.LapwingFreightData
import NR53.TieLabStockPiles

/-! The old thin cabinet comes from the actual input and its compressed shelf. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Shipment
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover
open Phys Phys.Reader Phys.Bands.Level Tables Front Ordinary Packing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {d k N : ℕ} {δ : ℝ}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
  {T : Fin (width z) → Fin (width z) → F} {board : Flip.Board F}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)} {machine : Stock.Engine F k δ}
open Wedge.Spin Spin.Deferred Spin.Deferred.Ledger
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool
open NR53.Branched.Rescan.Period.Bound Restitch
open Projection
variable {K N₀ : ℕ} {slots : Slim.Start F}
variable {I : Type*} {a₀ : I → Settings} {z₀ : I → State F} {s₀ : I → Slim.Start F}
  {N₁ : I → ℕ} {v₀ : I → Ledger.Log F} {y₀ : I → Reentry F}
  {v : Ledger.Log F} {y : Reentry F} {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Hidden Blocks
variable {solver : Code F (Blocks.Task F) IDs} {c₁ : ℕ}

set_option maxHeartbeats 1100000 in
theorem arrange
    (p : 0 < δ) (r : ∀ i, Room (a₀ i) (z₀ i) (N₁ i))
    (g : ∀ i, Renew.Feed.Shelf (z₀ i).2 (a₀ i).2.1.1 (N₁ i) (s₀ i)) (v₀ : I → Ledger.Log F) (y₀ : I → Reentry F) :
    Paced F (fun i => source (a₀ i) (z₀ i) (s₀ i) (v₀ i) (y₀ i))
      (fun i => target (a₀ i) (z₀ i) (s₀ i) (v₀ i) (y₀ i))
      (fun i => baseFee δ (a₀ i) (N₁ i)) (fun i => slow (N₁ i)) := by
  let q := fun i => slow (N₁ i)
  let t := fun i => baseFee δ (a₀ i) (N₁ i)
  let x := fun i => source (a₀ i) (z₀ i) (s₀ i) (v₀ i) (y₀ i)
  have b : Budget t := fun i => start_budget (r i) p
  have u := Paced.input (F:=F) (a:=x) (T:=t) (Q:=q)
  have j := u.fst.fst.thenFixed Renew.Feed.fixed_bare b
  have a := j.thenFixed fixed_args b
  have s := u.fst.snd
  have table := u.fst.thenPaid (old_tables p r)
  have tape := (a.fst.snd.pair s).seq (Stock.mapped_thin
    (fun i => cabinet (z₀ i)) s₀
    (fun i => Stock.Mapped.of_access (b:=query (a₀ i) (z₀ i)) ((g i).access _ _ _ _))
    (fun i => (Stock.present_le _).trans ((g i).book.trans
      ((memory_fee p (Booking.positive (r i))).trans (small_fare ..))))
    (fun i => (Stock.presentDepth_le _).trans (g i).tariff))
  have old := j.snd.snd.fst.snd
  have lower := tape.pair (table.pair old.fst.fst)
  have y := u.snd.snd.fst.fst.fst
  have now := u.snd.fst.pair (y.snd.pair y.fst.fst.snd.fst.fst)
  have archive := (a.snd.fst.pair j.fst.fst.snd).pair
    (a.fst.snd.snd.pair (j.snd.snd.snd.pair table))
  exact (lower.pair (now.pair archive)).pair (s.pair old.snd)

/-! Reconstruct both physical boards from a compact shelf, with the logarithmic charge for all temporary reads. -/
theorem paid_return
    (p : 0 < δ) (r : ∀ i, Room (a₀ i) (z₀ i) (N₁ i))
    (g : ∀ i, Renew.Feed.Shelf (z₀ i).2 (a₀ i).2.1.1 (N₁ i) (s₀ i))
    (cap : δ ≤ 1/2)
    (h : ∀ i, permit (a₀ i) (z₀ i) (v₀ i) (y₀ i) solver c₁ (N₁ i) δ) :
    Paced F (fun i => target (a₀ i) (z₀ i) (s₀ i) (v₀ i) (y₀ i))
      (fun i => (output (a₀ i) (z₀ i) (v₀ i) (y₀ i) solver).2)
      (fun i => baseFee δ (a₀ i) (N₁ i)) (fun i => slow (N₁ i)) := by
  have ship (i) : OpenBook (desk (a₀ i) (z₀ i) (v₀ i) (y₀ i)) (s₀ i)
      (a₀ i).2.1.1 (N₁ i) δ (openPrice δ (a₀ i).2.1.1 (N₁ i)) :=
    checked_book (r i) (g i) (h i).first p cap
  unfold permit at h
  apply (paced_rescue h ship p cap (fun i => slow (N₁ i))).mono
  intro i
  have l : (Slim.tariff (s₀ i).1:ℝ) ≤ 17 * (logFactor (N₁ i):ℝ) := by
    exact_mod_cast (g i).tariff
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl l)
    (zero_le_one.trans (ship i).budget)

end NR53.Branched.Rescan.Period.Shipment
