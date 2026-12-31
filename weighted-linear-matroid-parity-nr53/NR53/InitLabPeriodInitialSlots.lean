import NR53.InitLabPeriodStrideFirst
import NR53.LapwingCycleRunState
import NR53.LapwingLaunchFirst
import NR53.LapwingLaunchArchive
import NR53.InitLabPeriodLists

/-! Count the initial virtual pivots and bound the live markers by distinct row positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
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
namespace Projection

variable {K N₀ : ℕ} {slots : Slim.Start F}

def firstCount (a : Settings) (z : State F) :=
  height z + Fintype.card (Pivots a z)

def firstBook (a : Settings) (z : State F) :=
  (Ledger.source (width z) (height z) (entryTables a z)).issue F

def launchTurn (a : Settings) (z : State F) (slots : Slim.Start F) (board : Flip.Board F) :=
  firstTurn a z slots board (firstBook a z)

theorem Starting.pin_limit (b : Starting a z N A w τ C s) (q : Current a A w L z)
    (h : 0 < a.2.1.1) :
    Fintype.card (Pivots a z) ≤ a.2.1.1^8 := by
  change Fintype.card (Fin (Tables.leaves (entryTables a z)).1) ≤ _
  rw [Fintype.card_fin]
  exact virtual_length b.check (sizes q) q.rows h _

theorem live_rows (a : Settings) (z : State F)
    (τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z))
    (h : ∀ j, Stock.columns (width z) (upper a z) (Restart.Units τ j) = true) :
    (live a z).card ≤ height z := by
  rw [Stock.columns_rows] at h
  have small (j : ↥(live a z)) : (Restart.Units τ j).val < height z :=
    of_decide_eq_true (h j)
  let f := fun j : ↥(live a z) => (⟨_,small j⟩ : Fin (height z))
  have u : Function.Injective f := fun _ _ he =>
    Restart.unit_inj τ (Fin.ext (congrArg (@Fin.val (height z)) he))
  exact (Fintype.card_coe _).symm.le.trans
    ((Fintype.card_le_of_injective _ u).trans_eq (Fintype.card_fin _))

theorem Starting.first_reserve (b : Starting a z N A w τ C s) (q : Current a A w L z)
    (h : 0 < a.2.1.1)
    (v : ∀ j, Stock.columns (width z) (upper a z) (Restart.Units τ j) = true) :
    firstCount a z + (live a z).card ≤ 64*a.2.1.1^12 := by
  have p := (b.pin_limit q h).trans (Nat.pow_le_pow_right h (by decide : 8 ≤ 12))
  have y := live_rows a z τ v
  have := q.rows
  unfold firstCount
  omega

end Projection

end NR53.Branched.Rescan.Period
