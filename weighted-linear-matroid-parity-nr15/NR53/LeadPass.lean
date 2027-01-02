import NR53.LeadProject

/-! Derive every projected step from the actual revision, using the routed archive slots and the embedding of retained axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
variable {Z W : List (Fin n)} {cut len : ℕ → ℕ} {cnt : ℕ} {b : Bool}
  {A : Form F (Fin n → F)} {Y : Postorder.Job F} {u : Fin n ≃ Fin Y.width}
  {lag : Grid ℤ}

theorem traced (d : Postorder.Prepared D g b α π q s P₀ B A Z W)
    (slot : Crop.Slots e (D.next g) (Refill.tag x m))
    (room : α.zone ⊆ Set.range e)
    (paint : ∀ i, e i ∈ α.zone → tones m x.rows i = sideAt Z s (e i))
    (r : ∀ o < x.count, FollowsAt x m o) :
    Traced (D.session g) s Z x e α.zone := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,w,_,_⟩,_⟩ := d.refit
  refine ⟨room,slot.length,paint,?_,r⟩
  intro o v
  have t : o < D.count := v
  exact pass slot room (occurs w.taped (Nat.zero_le o) (by rwa [zero_add,← d.length]))

end NR53.Branched.Restitch
