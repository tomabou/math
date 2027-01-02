import NR15.Flag.CommonLand
import NR15.Flag.CommonTravel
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


set_option maxHeartbeats 1600000 in
theorem update
    (r : Conditions h n t b m) (fr : Fresh h.P h.d clocks)
    (sites : Ride.Sites t b K G φ) (o : special t b = false)
    (name : chosen t.pairs b.1.1 = J)
    (v : Settled h 1 clocks e A W P J S y b.2.2.2 (Nested.account W P K S 0)) :
    let out := run h n t y b m
    Ready h n t y b m ∧ Ride.Pass t b K G φ m out.2.2 out.2.1.2.1 ∧
      Settled h 1 (revise h.d 0 1 clocks) e A W (Port.view t out.2.1).dual J S out.1
        out.2.1.2.2.2 (Nested.account W (Port.view t out.2.1).dual K S 0) := by
  obtain ⟨I,i₁,i₂,k,O,D,book,side,j,g,eq,v,acc⟩ := v
  have ey : y = bunch g book side y.2.1 y.2.2 := Prod.ext eq rfl
  rw [ey]
  obtain ⟨q,p,z⟩ := travel r fr sites name v acc
  exact ⟨q,pass sites o p,land r v acc z⟩

end NR15.Stairs.Common

