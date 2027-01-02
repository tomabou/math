import NR15.Root.MdFolioSort
import NR15.Root.MdFolioStretch
import NR15.Root.MdFrame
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
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie

open NR53.Wedge.Spin.Deferred.Nested.Returning
variable {x' y' : Grid F} {q₀ : ℕ}
attribute [local instance] nonempty_world

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {k₁ m₂ : ℕ}
  {R₁ : Parent F I₀ n k₁ rel₁} {D₂ : I₀ → Act F n} {book₀ : Binder F}
  {moved : Upper (Fin n)} {leg : Branched.Layout p S n}
  {η : Fin n → ℤ} {echo : Flip.Board F} {z : Part F n}

open NR53.Branched.Reduce
open NR15.Tier.Track
variable {gate gate₀ : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}

variable {r₀ k₂ : ℕ}


open NR53.Repair.Actual.Middle.Veil.Prefixes
variable {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ}
    {side₀ : EntryData F} {grid : Grid F} {ν₀ : Fin n → Prop}

abbrev carrier (z : Part F n) (grid : Grid F) (D : NR53.Postorder.Split.Table) (p₀ : Mem ℕ) :=
  wheel z.z grid D p₀

structure Offer (task : Reprice.Task (Ordinary.Name p S₀) n)
    (side : EntryData F) (N H a b m L₀ : ℕ)
    (z : Part F n) (grid : Grid F) (D : NR53.Postorder.Split.Table) (p₀ : Mem ℕ)
    (mask : Mem Bool) (ν : Fin n → Prop) : Prop where
  ok : z.Valid
  travel : Tilt.Travel n N H a b m z.shape z.owner z.fees z.bits z.chart D p₀ z.lit
  short : Matching.Loose z.bits z.chart z.lit N H a
  lined : Match.Lined (Bands.colors n z.lit)
    (lowTable z.chart z.lit N H a (Spin.physical z.medium)) grid
  access : Given task side z
  count : z.chart.1 ≤ 10*n
  tracked : ∀ i : Fin n, mask i.val = true ↔ ν i
  ticket : Tidy.LowInvoice n z.chart ν L₀ N H a z.lit
  stable : ∀ k ∈ Matching.chosen n N H a z.chart z.lit ν,
    ∀ i ∈ Old.area n z.chart k, ∀ j ∈ Old.area n z.chart k,
      (ordered n z.lit).symm i < (ordered n z.lit).symm j ↔ i < j
  earlier : ∀ k ∈ Matching.chosen n N H a z.chart z.lit ν,
    NR15.Pine.Earlier n z.chart (Old.area n z.chart k) z.chart.1


theorem accepts (w : z₁.width = n)
    (d : Shell.Permit n N H a (b+1) m z₁.old D₀ p₀ z₁.board.2.1) :
    Pivot.Filed (wheel z₁ grid D₀ p₀) N H a b m := by
  subst n
  exact ⟨(inferInstance : NeZero z₁.width),d⟩

theorem watches (ok : Shelf.Ok z₁ c r₁ ρ π τ s Q A₀ W)
    (tr : Tilt.Travel n N H a b m c ρ π s z₁.old D₀ p₀ z₁.board.2.1)
    (lined : Match.Lined (Bands.colors n z₁.board.2.1)
      (lowTable z₁.old z₁.board.2.1 N H a (Spin.physical (forestForm W A₀))) grid) :
    Shelf.Seen z₁ (Pivot.view (wheel z₁ grid D₀ p₀) N H a b m)
      c r₁ ρ π τ s Q A₀ W := by
  have wz := ok.width
  subst n
  have y := tr.permit
  have u := y.latter (e:=false) (K:=Spin.physical (forestForm W A₀)) lined
  have p := y.toLayout.viewAll_ok ok.values.alt u
  change ContactsAt z₁.old (Bands.colors z₁.width z₁.board.2.1) _
    (Pivot.view (wheel z₁ grid D₀ p₀) N H a b m) at p
  rw [tr.tint] at p
  exact ContactsAt.seen tr.bound.toRaw p ok

namespace Offer
variable (v : Offer task side₀ N H a b m k₂ z grid D₀ p₀ mask ν₀)
include v

theorem filed : Pivot.Filed (carrier z grid D₀ p₀) N H a b m :=
  accepts v.ok.width v.travel.permit

theorem seen : z.Watched (Pivot.view (carrier z grid D₀ p₀) N H a b m) :=
  watches v.ok v.travel v.lined
end Offer

namespace Shown
variable (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
  (cold : Reserve P₀ base stub N H a b M₀ f active flags)
  (hot : Stowed g N H a b M₀)
  (claim : Claim P₀ D base g f mask Δ)
include ans

variable (tr : Tilt.Travel n N H a b m z.shape z.owner z.fees z.bits z.chart D₀ p₀ z.lit)
  (sc : g.Left)
  (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
  (u₀ : Unfolded P₀ D g f z log mask Y W K)
include hot cold tr sc


omit sc in
theorem loose : Matching.Loose z.bits z.chart z.lit N H a := by
  intro i x j y l e t
  change big (Slice.sort N H a) (Bands.colors n z.lit) _
  rw [tr.tint]
  exact hot.low_distinct cold.ready (x:=dossier n g.z f.z log stub mask) ⟨rfl,rfl,rfl,rfl⟩
    (ans.stain cold.price) i x j y l e t

include claim in
theorem offer (wide : 2 ≤ n) (f₀ : FirstOn g.bits g.shape.hiddenᶜ)
    (f₁ : FirstOn f.bits Set.univ) (h₀ : Given task side₀ z)
    (li : Match.Lined (Bands.colors n z.lit)
      (lowTable z.chart z.lit N H a (Spin.physical z.medium)) grid) :
    Offer task side₀ N H a b m (32*Δ.card) z grid D₀ p₀ mask (fun i => i ∈ Δ) := by
  refine ⟨ans.built,tr,ans.loose cold hot tr,li,h₀,?_,claim.taskMask,
    ans.low_invoice cold hot claim tr,ans.stable cold hot tr f₀ f₁,?_⟩
  · exact hot.budget_nodes cold.ready (x:=dossier n g.z f.z log stub mask) ⟨rfl,rfl,rfl,rfl⟩
      (ans.stain cold.price) wide
  exact fun k h => (ans.merge cold hot tr sc).early k h.1 h.2

end Shown
end NR15.Root.Cargo
