import NR15.Root.MdTransitPaid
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

variable {side₀ : EntryData F} {R : ℝ}

abbrev Given (task : Reprice.Task (Ordinary.Name p S₀) n) (side₀ : EntryData F)
    (g : Part F n) :=
  NR15.Flag.Glass.Access g.shape side₀.1 side₀.2.1 side₀.2.2.1 task g.fees g.endFee g.bits g.edge

def packBack (n d N H a b M : ℕ) (old : Mem Bool) (q q₁ : Mem ℕ)
    (x : Pivot.Scroller F) (log : Binder F) (r : ℕ) (side₀ : EntryData F) :
    Shipment F := ((n,d,x,N,H,a,b,M),old,(q,q₁),log,(r,side₀))

set_option maxHeartbeats 1600000 in
theorem transit_charge (a₀ : inside old P₀.base)
    (v : Active g d₀ N H a b M)
    (p₀ : Config task A w L P₃ D J S log j₀ g)
    (u : Nested.Cycle.Bound e P₀ P₃) (hi : Indices e q q₁)
    (tax : Pivot.budget δ N H M ≤ R)
    (bd : NR15.Flag.Macro.Migrate.cost N H ≤ R) (rows : r ≤ N)
    (cp : Ledger.allowance n j₀ ≤ R) :
    Shipment.Charge (packBack n d₀ N H a b M old q q₁ g.actual log r side₀) δ R := by
  obtain ⟨e',idx,fixed,ord⟩ := prepare_order a₀ v p₀.stock u hi
  have z := (idx.cost p₀.stock.2.2.log).mono cp
  exact ⟨v.scan.filed,tax,z.len,v.fits idx,bd,rows,z⟩

end NR15.Root.Cargo
