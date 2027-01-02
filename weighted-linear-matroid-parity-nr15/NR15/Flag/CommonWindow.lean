import NR15.Flag.CommonReturn
import NR15.Tier.LeDay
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

theorem debit (z : Conditions h n t b m) :
    Pitch.Enough h clocks (revise h.d 0 1 clocks) 1 0 (0+2*(4*m)) := by
  exact Pitch.revise_enough (by have := z.slice;omega)

theorem Conditions.margin (z : Conditions h n t b m)
    (fr : Fresh h.P h.d clocks) :
    4*m ≤ h.height 1 - h.time clocks 1 := by
  have := z.valid.lapse fr z.level
  have : h.slice ≤ h.time clocks 1 := h.meter
  have := z.slice
  omega

theorem transfer {p r q : ℕ} {w : Fin p → ℤ} {L L' : Prices r q}
    {J K : Selection p} {s : Selection r} {z : ℤ}
    (e : Nested.account w L J s z = Nested.account w L K s 0) :
    Nested.account w L' J s z = Nested.account w L' K s 0 := by
  unfold Nested.account NR53.potential at *
  omega

theorem window (z : Conditions h n t b m)
    (fr : Fresh h.P h.d clocks)
    (v : RunAt h 1 clocks e A W P O D J S book side j g deck E b.2.2.2) :
    Margin g.shape g.chart (0 + 4*m) ∧ g.chart.1 ≤ 10*n ∧
    Slice.Depth n g.chart (Weave.marked h.N h.H h.b (rowBits n h.rows) g.chart) (h.depth 1) := by
  have u := v.work.usable z.valid fr z.level
  have st := Stowed.ready v.work.live.ready
  refine ⟨?_,?_,?_⟩
  · intro l α h₀
    obtain ⟨i,p,q⟩ := u.high _ _ h₀
    exact ⟨i,p,by have := z.margin fr;omega⟩
  · have := st.long
    have := NeZero.pos n
    omega
  rw [← v.work.live.check]
  exact u.low.marked st.bound.pos (by have := h.sizes z.level;omega)

end NR15.Stairs.Common

