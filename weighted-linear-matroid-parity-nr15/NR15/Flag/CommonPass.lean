import NR15.Flag.CommonDepart
import NR15.Flag.CommonReturn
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


variable [NeZero n]
  {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {side : EntryData F} {book : Binder F} {g : Part F n}
  {I : Type} [Fintype I] [DecidableEq I]
  {O : Parent F I n k (mates (Branched.layout e))}
  {D : I → Act F n} {deck : Deck F} {E : Mem ℕ}
local notation "S" => Snapshot.live (Ride.shadow t b K)
local notation "P" => Snapshot.dual (Ride.shadow t b K)
local notation "W" => markedCost t.charge (Snapshot.marks (Ride.shadow t b K))
local notation "A" => t.array.matrix


theorem pass
    (sites : Ride.Sites t b K G φ) (o : special t b = false)
    (p : Presented A K (Ride.tree t b) G φ (Ride.rates t b) b.1.2 e S
      (desk h n t y b).2 m) :
    Ride.Pass t b K G φ m (run h n t y b m).2.2 (run h n t y b m).2.1.2.1 := by
  obtain ⟨sub,E,L',y₀,z₀,D₁,r,q,s⟩ := p
  exact Ride.mounted_pass sites o s

end NR15.Stairs.Common

