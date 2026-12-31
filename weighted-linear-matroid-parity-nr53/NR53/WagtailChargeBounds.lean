import NR53.WideLabUpperWaveSizes
import NR53.WagtailMoveFibre

/-! The four-way retention scan cannot create any rows or exceed the original width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Crop

open Nested

theorem Capacity.rows_at {z : Restart.Labels} (d : Capacity x) (h : z.size = x.width) :
    (x.packAt (x.updateAt z)).rows ≤ x.height := by
  refine le_trans ?_ d.rows
  let f := fun i => z.includeAt i && x.current.2.2.1 i
  have q : Lists x.current.2.2.1 x.width (visible x.current) := by
    unfold visible
    rw [d.same]
    exact enumerate_spec _ _
  change (enumerate f z.size).1 ≤ _
  rw [h]
  rw [← enumerated (enumerate_spec _ _),← enumerated q]
  apply card_le_card
  intro i m
  obtain ⟨y,k⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨y,(Bool.and_eq_true _ _ |>.mp k).2⟩

structure FitsAt (x : Wave F) (α : Addresses) : Prop where
  width : (x.packAt α).width ≤ x.width
  rows : (x.packAt α).rows ≤ x.height
  issue : Contacts.Remap.Runs.Short.Sound (x.packAt α) x.notes x.mapAt

theorem fits_at {z : Restart.Labels} (h : z.size = x.width) (d : Capacity x)
    (s : Contacts.Remap.Runs.Short.Sound (x.packAt (x.updateAt z)) x.notes x.mapAt) :
    FitsAt x (x.updateAt z) :=
  ⟨(Restart.sort_bound _ _ _).trans h.le,d.rows_at h,s⟩

end NR53.Branched.UpperFile.Wave
