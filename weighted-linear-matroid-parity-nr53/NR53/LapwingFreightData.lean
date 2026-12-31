import NR53.LapwingFreightPrice
import NR53.LapwingThawProgram

/-! The final array job uses the physical input carried across the period. -/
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

def desk (a : Settings) (z : State F) (v : Ledger.Log F) (y : Reentry F) :=
  atEnd (height z) a.1.2 (cabinet z) z.2.2 (entryTables a z) v y

def startData (a : Settings) (z : State F) :=
  (Uncut.thin (cabinet z),entryTables a z,z.2.1.2.1.1)

def source (a : Settings) (z : State F) (slots : Slim.Start F)
    (v : Ledger.Log F) (y : Reentry F) :=
  (Booking.original a z slots,v,y)

def target (a : Settings) (z : State F) (slots : Slim.Start F)
    (v : Ledger.Log F) (y : Reentry F) :=
  ((startData a z,(desk a z v y).blank),slots,z.2.1.2.2)

def permit (a : Settings) (z : State F) (v : Ledger.Log F) (y : Reentry F)
    (solver : Code F (Blocks.Task F) IDs) (c N : ℕ) (δ : ℝ) :=
  Authorized (width z) (height z) a.2.1.1 N (cabinet z) (entryTables a z)
    z.2.1.2.1.1 (desk a z v y) z.2.1.2.2 solver c δ

def output (a : Settings) (z : State F) (v : Ledger.Log F) (y : Reentry F)
    (solver : Code F (Blocks.Task F) IDs) :=
  recoverBoards solver (width z) (height z) (cabinet z) (entryTables a z)
    z.2.1.2.1.1 (desk a z v y) z.2.1.2.2

/-! Computing the entry arrays from the physical input, with an explicit fee for every mask entry. -/
def baseFee (δ : ℝ) (a : Settings) (N : ℕ) := fare δ a.2.1.1 N
def slow (N : ℕ) := 17 * logFactor N

theorem start_budget (r : Room a z N) (p : 0 < δ) :
    1 ≤ baseFee δ a N :=
  (entry_floor p r).1.trans (cheap ..)

theorem old_tables
    (p : 0 < δ) (r : ∀ i, Room (a₀ i) (z₀ i) (N₁ i)) :
    Paid F (fun i => Booking.original (a₀ i) (z₀ i) (s₀ i))
      (fun i => entryTables (a₀ i) (z₀ i)) (fun i => baseFee δ (a₀ i) (N₁ i)) := by
  let y := fun i => Booking.original (a₀ i) (z₀ i) (s₀ i)
  let t := fun i => baseFee δ (a₀ i) (N₁ i)
  have b : Budget t := fun i => start_budget (r i) p
  have u := Paid.input (F:=F) (a:=y) (T:=t)
  have g := u.fst.thenFixed Renew.Feed.fixed_bare b
  have step (i : I) := (entry_floor p (r i)).2
  exact (g.seq (pay_entry _ b (fun i => (step i).1.trans (cheap ..))
    (fun i => (step i).2.1.trans (cheap ..)) (fun i => (step i).2.2.trans (cheap ..)))).fst

end NR53.Branched.Rescan.Period.Shipment
