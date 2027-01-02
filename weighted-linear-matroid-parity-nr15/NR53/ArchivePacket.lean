import NR53.ArchiveSelect
import NR53.ArchivePush
import NR53.ArchiveAssemble
import NR53.SparseUpdateTransfer
import NR53.UncutThinExact

/-! A thin drive is determined by the anchored clock, the source array, and the remaining time. The source array and prices have explicit zero tails. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
open Phys.Uncut.SparseUpdate
variable {d₀ : Alarm.Record} {f : Mem F} {p m₀ : Mem ℕ}
variable {z : Mem (Data F)} {g : Pile F}
open EchoCheck Pulse.Journal
variable {b₀ : Motion} {ν : Stream.Stamp} {x : Cabinet F}
open Skew Skew.Hubs Phys.Uncut
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → Wedge.FamilyOut F (Fin n)} {y : Cabinet F}
variable (v : Look R x P) (e : Stream.Represents ν x)
  (l₀ : aligned ν x) (c : EchoCheck.closed (climb x) = true)
  (h : Listed n d₀ f) (u₀ : ∀ i < n, f i = factorAt (contact x) i)

structure Square (x : Cabinet F) : Prop where
  columns : ∀ i ≥ x.1.1.1.1.1.1, x.1.1.1.1.2.2.2 i = 0
  prices : ∀ i ≥ x.1.1.1.1.1.1, x.1.1.1.2 i = 0
  unused : ∀ i ≥ x.1.1.1.1.1.1, x.2 i = blankPile F

theorem square_next (x : Cabinet F) : Square (hopBack x) := by
  constructor
  · intro i t
    exact tab_out _ _ t
  · intro i t
    change newPrice x.1.1 (contact x) (elapsed x) i = 0
    unfold newPrice
    exact tab_out _ _ t
  intro i t
  exact tab_out _ _ t

include e l₀

end NR53.Front.Archive
