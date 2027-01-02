import NR15.Root.MdPass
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

def rewind (n d₀ N H a b M : ℕ) (q q₁ : Mem ℕ) (x : Pivot.Scroller F) : Rig F :=
  rig n d₀ q q₁ x.1 x.2.1 x.2.2 (Pivot.view x N H a b M) x.1.board.2.2

namespace Active
variable (v : Active g d₀ N H a b M)
   (hi : Indices e q q₁)
include v hi
local notation "job₁" => (rewind n d₀ N H a b M q q₁ g.actual)

theorem fits : Fits (job₁) N H := (v.rearward hi).fits

set_option maxHeartbeats 1800000 in
theorem back (ord : ∀ i j, e i ∉ g.shape.hidden → e j ∉ g.shape.hidden → (e i < e j ↔ i < j)) :
    let y := backward (job₁)
    ∃ z c Q A₀,
    let g' := rotated g e z y.2.2 y.1.2.2 c Q A₀
    UpperFrame e.toEmbedding g.shape c ∧ Tracks e.toEmbedding g.op A₀ ∧
      Projects e.toEmbedding g.offer Q ∧ Stowed g' N H a b M ∧
      g'.Watched y.2.1 ∧ g'.Left ∧ g'.actual = y.1 := by
  intro y
  obtain ⟨t,ξ,P,E,fr,tr,pr,ok,w,l⟩ := (v.rearward hi).back
  rw [← v.check] at t ok w l
  refine ⟨_,ξ,P,E,fr,tr,pr,shifted (g:=g) (e:=e) t v.ready fr ok l,w,?_,rfl⟩
  exact partial_data t v.scan.tray.rated v.complete fr
    (fun i j a b => ord i j (mt fr.hidden.mpr a) (mt fr.hidden.mpr b))
    ok.tape ok.length v.sorted

end Active
end NR15.Root.Cargo
