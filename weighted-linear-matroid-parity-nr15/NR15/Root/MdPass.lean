import NR15.Root.MdCycleScene
import NR15.Root.MdStowedShift
import NR15.Root.MdCycleReady
import NR15.Root.MdTrial
import NR15.Flag.MZRotate
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
abbrev Part.Scan (g : Part F n) (N H a b M : ℕ) :=
  Pivot.Roll n N H a b M g.z g.grid g.cuts g.index g.shape g.root g.owner g.fees g.endFee g.bits g.offer g.op g.edge
abbrev Part.File (g : Part F n) := replica n g.fees g.chart
abbrev Part.preview (g : Part F n) (N H a b M : ℕ) := Pivot.view g.actual N H a b M
abbrev Part.Watched (g : Part F n) (V : Grid F) :=
  Shelf.Seen g.z V g.shape g.root g.owner g.fees g.endFee g.bits g.offer g.op g.edge
abbrev Part.Left (g : Part F n) :=
  NR15.Root.Migrate.Partial n g.File (Colors.openSlots n g.File g.shape)

structure Active (g : Part F n) (d₀ N H a b M : ℕ) : Prop where
  scan : g.Scan N H a b M
  check : g.bits = rowBits n d₀
  room : 13*(n+1) ≤ N
  rows : d₀ ≤ H*H
  cap : d₀ ≤ n
  bound : 2*(4*(b+1)+5) ≤ H
  sorted : NR15.Canopy.Sorted n g.chart

namespace Active
variable (v : Active g d₀ N H a b M)
include v

theorem ready : Part.Ready g N H a b M := by
  have h := v.scan.tray
  have l := h.room
  exact ⟨v.scan.ok,⟨h.toStored,⟨l.room,l.span,l.scale,l.hinge,v.bound,l.small⟩,
    h.tint,h.leaves,h.tally,h.count,h.rows,h.run⟩,v.scan.lined⟩

theorem complete : NR15.Root.Migrate.Complete n g.File := by
  have fee : ∀ i ∈ g.shape.zone, g.File.table.2 i.val = g.fees i :=
    fun i _ => dite_eq_left i.isLt
  exact NR15.Root.Migrate.complete v.scan.ok.tape v.scan.ok.length fee
    (v.scan.tray.rated g.File rfl fee)

theorem rearward (hi : Nested.Cycle.Indices e q q₁) :
    NR15.Flag.Macro.Migrate.Pass n d₀ a N H g.z (g.preview N H a b M) g.grid g.cuts g.index
      g.shape g.root g.owner g.fees g.endFee g.offer g.op g.edge e q q₁ := by
  have l := long v.ready
  have h := v.scan.tray
  have m := h.run
  have p := NeZero.pos n
  refine ⟨?_,?_,?_,?_,?_,⟨hi.direct,hi.back⟩,show g.chart.1 ≤ 10*n by omega,
    v.room,by omega,v.cap,v.rows⟩
  · rw [← v.check];exact v.scan.ok
  · rw [← v.check];exact v.scan.seen
  · rw [← v.check];exact h.bound
  · exact h.tint.trans v.check
  rw [← v.check,← h.tint]
  exact v.scan.lined
end Active

end NR15.Root.Cargo
