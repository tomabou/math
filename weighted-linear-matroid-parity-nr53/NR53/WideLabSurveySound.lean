import NR53.WideLabSurveyEligible
import NR53.SparsePressJoint

/-! Verify run normalization and pin addresses after compacting the axis set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Contacts.Remap
variable {e : Fin x.left ↪ Fin x.width} {φ f : Fin x.left → Fin x.left}
  {a : Upper (Fin x.left)}
  {Q : FamilyOut F (Fin x.left)}
  {G : Ext F (Fin x.left → F) ≃ₗ[F] Ext F (Fin x.left → F)}
  {T : Fin x.left → FamilyOut F (Fin x.left)}
variable (u : Moved x c root π q s A₁ C W e φ a Q G f T)
include u

theorem Moved.admissible (g : Eligible x M D Z) :
    Runs.Valid x.shrink.order x.notes := by
  have v : Restart.Divided x.shrink x.notes := survey_blocks g.valid
  have t := u.print.stays.taped
  have r : x.shrink.count = a.nodes := u.print.count
  refine ⟨v.reindex,?_,?_,?_,u.layout.bound,?_,?_⟩
  · apply Postorder.sound (e:=Equiv.refl _) (L:=a.zone)
    have b := t.span
    rw [zero_add,← r] at b
    exact b
  · intro i b
    exact tab_in 0 id b
  · intro i b
    exact tab_in 0 id b
  · intro i b e
    change i < x.shrink.rows
    change tab false x.shrink.width (fun i => decide (i < x.shrink.rows)) i = true at e
    rw [tab_in _ _ (show i < x.shrink.width from b),decide_eq_true_eq] at e
    exact e
  intro o b
  obtain ⟨j,_,f,hj,_⟩ := t.colors (Nat.zero_le o) (by rw [zero_add,← r];exact b)
  change x.shrink.order.pin o = j.val at f
  change rectangle x.shrink.count x.shrink.width x.shrink.archive.2.2 o j.val = 1 at hj
  rw [rectangle_in _ (show o < x.shrink.count from b) j.isLt] at hj
  change x.shrink.archive.2.2 o (x.shrink.order.pin o) = 1
  rwa [f]

theorem Moved.sound (g : Eligible x M D Z) :
    Runs.Short.Sound x.shrink x.notes x.mapAt := by
  refine ⟨u.admissible g,?_,survey_correct_spots g.valid⟩
  intro i h
  let j : Fin x.left := ⟨i,h⟩
  have r : x.shrink.label i = (e j).val := u.layout.label j
  rw [r]
  exact ⟨(e j).isLt,u.layout.pos j⟩

end Wave
end NR53.Branched.UpperFile
