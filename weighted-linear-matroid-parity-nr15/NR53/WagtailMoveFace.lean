import NR53.WagtailMoveFibre
import NR53.InitLabPeriodTaggedTree
import NR53.InitLabPeriodLaunchpad

/-! The range contains every hidden axis. No large virtual component shrinks into a pair when its head is changed. -/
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
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Contacts.Remap
variable {e : Fin α.1.1 ↪ Fin x.width} {φ f : Fin α.1.1 → Fin α.1.1}
  {a : Upper (Fin α.1.1)}
  {Q : FamilyOut F (Fin α.1.1)}
  {G : Ext F (Fin α.1.1 → F) ≃ₗ[F] Ext F (Fin α.1.1 → F)}
  {T : Fin α.1.1 → FamilyOut F (Fin α.1.1)}
open Restitch Rescan.Period
variable {root' : Fin x.width → Fin x.width}

def LargeBlocks {n : ℕ} (c : Upper (Fin n)) (root : Fin n → Fin n) :=
  ∀ i ∈ c.hidden, ¬TwoAxes {k | root k = root i}

theorem Repacked.large (h : Repacked x α c root' π q s A₁ C e φ a Q G f T)
    (u : LargeBlocks c root)
    (l : Refill.Labels root ρ c) (n : Refill.Labels root' ρ' c)
    (g : c.Changed ρ ρ' Z) (out : ∀ i ∉ c.hidden, root' i = root i) :
    LargeBlocks a φ := by
  rintro i hi ⟨j,k,y⟩
  have d := h.print.frame.hidden.mp hi
  refine u (e i) d ⟨e j,e k,?_⟩
  intro m r
  have hm := ((l.cut_at g d).2.2.2 m r).1
  obtain ⟨z,rfl⟩ := h.zone (c.hidden_subset hm)
  have same := same_fibre l n g out (show root (e z) = root (e i) from r)
  have tie := e.injective ((h.label z).trans (same.trans (h.label i).symm))
  exact (y z tie).imp (congrArg e) (congrArg e)

/-! A reconstructed file has exactly the surface form and routed records required to reopen the directory. -/
theorem Repacked.face (h : Repacked x α c root π q s A₁ C e φ a Q G f T)
    (g : Eligible x M D Z) :
    let B := C.pull (Spin.Crop.incl F e)
    let K := Spin.physical (forestForm B G)
    Bound.Face (x.cooledAt α) φ a K (q ∘ e) Q G ∧
      ∃ f' T', Tops (x.cooledAt α) K φ (Bound.origins (x.cooledAt α) α.1.1) (q ∘ e)
        (x.cooledAt α).count a.full G Q f' T' := by
  obtain ⟨_,k,t⟩ := h.cooled_top g
  exact ⟨⟨k,h.print.leaves,k.kept.taped.built.surface h.shown.cross⟩,t⟩

end NR53.Branched.UpperFile.Wave
