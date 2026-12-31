import NR53.LapwingFreightSupply
import NR53.InitLabPeriodStrideEntry
import NR53.InitLabPeriodInitialSlots
import NR53.GrebeFirstBoard
import NR53.WideLabLedgerSeed
import NR53.WideLabHiddenEntry
import NR53.LapwingBillingPairs

/-! Charge the exact input used by the first projected board. -/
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

def beginTurn (a : Settings) (z : State F) (s : Slim.Start F) :=
  launchTurn a z s (projected a z)

def ticket (a : Settings) (z : State F) (N : ℕ) :=
  Hidden.Ticket (width z) (height z) a.2.1.1 N (cabinet z) (entryTables a z) z.2.1.2.1.1

set_option maxHeartbeats 1100000 in
theorem paid_init
    (p : 0 < δ) (r : ∀ i, Room (a₀ i) (z₀ i) (N₁ i))
    (g : ∀ i, Renew.Feed.Shelf (z₀ i).2 (a₀ i).2.1.1 (N₁ i) (s₀ i)) :
    Paced F (fun i => Booking.original (a₀ i) (z₀ i) (s₀ i))
      (fun i => startData (a₀ i) (z₀ i))
      (fun i => baseFee δ (a₀ i) (N₁ i)) (fun i => slow (N₁ i)) := by
  let q := fun i => slow (N₁ i)
  let t := fun i => baseFee δ (a₀ i) (N₁ i)
  let x := fun i => Booking.original (a₀ i) (z₀ i) (s₀ i)
  have b : Budget t := fun i => start_budget (r i) p
  have u := Paced.input (F:=F) (a:=x) (T:=t) (Q:=q)
  have j := u.fst.thenFixed Renew.Feed.fixed_bare b
  have a := j.thenFixed fixed_args b
  have tape := (a.fst.snd.pair u.snd).seq (Stock.mapped_thin
    (fun i => cabinet (z₀ i)) s₀
    (fun i => Stock.Mapped.of_access (b:=query (a₀ i) (z₀ i)) ((g i).access _ _ _ _))
    (fun i => (Stock.present_le _).trans ((g i).book.trans
      ((memory_fee p (Booking.positive (r i))).trans (small_fare ..))))
    (fun i => (Stock.presentDepth_le _).trans (g i).tariff))
  exact tape.pair (((old_tables (s₀:=s₀) p r).paced q).pair j.snd.snd.fst.snd.fst.fst)

/-! Generate the initial journal from the computed tables and the cabinet dimensions. -/
theorem entry_le_base (a : Settings) (N : ℕ) (δ : ℝ) :
    entryFee δ a.2.1.1 N 15 ≤ baseFee δ a N :=
  (le_mul_of_one_le_left (by unfold entryFee; positivity)
    (show (1:ℝ) ≤ 1000000002 by norm_num)).trans (small_fare ..)

theorem space_le_base (r : Room a z N) (p : 0 < δ) :
    (N:ℝ) ≤ baseFee δ a N :=
  (fee_lower (Booking.positive r) p).trans (entry_le_base ..)

theorem paid_log (s₀ : I → Slim.Start F)
    (p : 0 < δ) (r : ∀ i, Room (a₀ i) (z₀ i) (N₁ i)) :
    Paid F (fun i => Booking.original (a₀ i) (z₀ i) (s₀ i))
      (fun i => firstBook (a₀ i) (z₀ i))
      (fun i => baseFee δ (a₀ i) (N₁ i)) := by
  let t := fun i => baseFee δ (a₀ i) (N₁ i)
  let x := fun i => Booking.original (a₀ i) (z₀ i) (s₀ i)
  have b : Budget t := fun i => start_budget (r i) p
  have u := Paid.input (F:=F) (a:=x) (T:=t)
  have s := u.fst.snd.snd.fst.fst.fst.fst.fst
  have a := old_tables (s₀:=s₀) p r
  have k := a.snd.snd.snd.snd
  have j := k.snd.snd.snd
  have y := s.pair (j.fst.pair (k.fst.pair j.snd.snd))
  have w (i : I) : width (z₀ i) ≤ N₁ i := by have := (r i).span; omega
  exact y.seq (Ledger.paid_issue
    (fun i => Ledger.source (width (z₀ i)) (height (z₀ i)) (entryTables (a₀ i) (z₀ i))) b
    (fun i => (Nat.cast_le.mpr (w i)).trans (space_le_base (r i) p)))

/-! Run the charged projection and initial journal through the actual opening program. -/
theorem paid_projection
    (p : 0 < δ) (r : ∀ i, Room (a₀ i) (z₀ i) (N₁ i))
    (g : ∀ i, Renew.Feed.Shelf (z₀ i).2 (a₀ i).2.1.1 (N₁ i) (s₀ i))
    (cap : δ ≤ 1/2) (h : ∀ i, ticket (a₀ i) (z₀ i) (N₁ i)) :
    Paced F (fun i => Booking.original (a₀ i) (z₀ i) (s₀ i))
      (fun i => projected (a₀ i) (z₀ i))
      (fun i => baseFee δ (a₀ i) (N₁ i)) (fun i => slow (N₁ i)) := by
  unfold ticket at h
  exact (paid_init p r g).seq ((Hidden.paced_entry p cap h _).mono
    (fun i => entry_le_base (a₀ i) (N₁ i) δ))

set_option maxHeartbeats 1300000 in
theorem start_turn
    (p : 0 < δ) (r : ∀ i, Room (a₀ i) (z₀ i) (N₁ i))
    (g : ∀ i, Renew.Feed.Shelf (z₀ i).2 (a₀ i).2.1.1 (N₁ i) (s₀ i))
    (cap : δ ≤ 1/2) (h : ∀ i, ticket (a₀ i) (z₀ i) (N₁ i))
    (d : ∀ i, ∀ j < width (z₀ i), (entryTables (a₀ i) (z₀ i)).depths j ≤ 4*(a₀ i).2.1.1^2)
    (k : ∀ i, Kit.Ready (beginTurn (a₀ i) (z₀ i) (s₀ i)).kit ((a₀ i).2.1.1^2) (N₁ i)) :
    Paced F (fun i => Booking.original (a₀ i) (z₀ i) (s₀ i))
      (fun i => (beginTurn (a₀ i) (z₀ i) (s₀ i)).source)
      (fun i => baseFee δ (a₀ i) (N₁ i)) (fun i => slow (N₁ i)) := by
  let q := fun i => slow (N₁ i)
  let t := fun i => baseFee δ (a₀ i) (N₁ i)
  let x := fun i => Booking.original (a₀ i) (z₀ i) (s₀ i)
  have b : Budget t := fun i => start_budget (r i) p
  have u := Paced.input (F:=F) (a:=x) (T:=t) (Q:=q)
  have a := paid_projection p r g cap h
  have b := (paid_log s₀ p r).paced q
  have c (i : I) : Booking.Good (a₀ i) (z₀ i) (s₀ i) (projected (a₀ i) (z₀ i))
      (firstBook (a₀ i) (z₀ i)) (N₁ i) := ⟨r i,g i,d i,k i⟩
  exact (u.fst.pair (u.snd.pair (a.pair b))).seq
    (((Booking.program p c).snd.mono (fun i => cheap δ (a₀ i) (N₁ i))).cap
      (fun i => by unfold q slow; omega))

end NR53.Branched.Rescan.Period.Shipment
