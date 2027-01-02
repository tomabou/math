import NR15.Root.MdFrame
import NR15.Root.MdFlight
import NR15.Root.MdFolioSort
import NR15.Root.MdTransitClear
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
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}

variable {D₀ : NR53.Postorder.Split.Table}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
theorem watching (v : Tilt.StoredRoll n N H a b M z₁ y₁ D₀ p₁ c r₁ ρ π τ s Q A₀ W) :
    Shelf.Seen z₁ (Pivot.view (Pivot.wheel z₁ y₁ D₀ p₁) N H a b M)
      c r₁ ρ π τ s Q A₀ W := by
  have wz := v.ok.width
  subst n
  have y := v.tray.permit
  have u := y.latter (e:=false) (K:=Spin.physical (forestForm W A₀)) v.lined
  have p := y.toLayout.viewAll_ok v.ok.values.alt u
  change ContactsAt z₁.old (Bands.colors z₁.width z₁.board.2.1) _
    (Pivot.view (Pivot.wheel z₁ y₁ D₀ p₁) N H a b M) at p
  rw [v.tray.tint] at p
  exact ContactsAt.seen v.tray.bound.toRaw p v.ok

structure OpenFrame (g : Part F n) (d₀ N H a b M : ℕ) : Prop where
  ready : Part.Ready g N H a b M
  check : g.bits = rowBits n d₀
  room : 13*(n+1) ≤ N
  cap : d₀ ≤ n
  sorted : NR15.Canopy.Sorted n g.chart
  rows : d₀ ≤ H*H

namespace OpenFrame
variable (v : OpenFrame g d₀ N H a b M)
include v

theorem complete : NR15.Root.Migrate.Complete n g.File :=
  calibrated_file v.ready.ok.tape v.ready.ok.length v.ready.tray.rated

theorem rearward (hi : Indices e q q₁) :
    NR15.Flag.Macro.Migrate.Pass n d₀ a N H g.z (g.preview N H a b M) g.grid g.cuts g.index
      g.shape g.root g.owner g.fees g.endFee g.offer g.op g.edge e q q₁ := by
  have l := (Stowed.ready v.ready).long
  have h := v.ready.tray
  have m := h.run
  have p := NeZero.pos n
  refine ⟨?_,?_,?_,?_,?_,⟨hi.direct,hi.back⟩,show g.chart.1 ≤ 10*n by omega,
    v.room,by omega,v.cap,v.rows⟩
  · rw [← v.check];exact v.ready.ok
  · rw [← v.check];exact watching v.ready
  · rw [← v.check];exact h.bound
  · exact h.tint.trans v.check
  rw [← v.check,← h.tint]
  exact v.ready.lined

end OpenFrame
end NR15.Root.Cargo
