import NR53.TidySide
import NR53.ContactProduct

/-! Decomposition into the contacts to move to immediate children and the entries to retain. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}

theorem masked_alt (K : Form F V) (u : ∀ i j, ρ i j → ρ j i) :
    Alt (Contacts.mask ρ (physical K)) := by
  classical
  apply alt_of_entries
  · intro i
    simp [Contacts.mask,physical,(K.table_alt (axis F)).diagonal]
  · intro i j
    by_cases h : ρ i j
    · simp only [Contacts.mask,of_apply,ite_eq_left h,ite_eq_left (u _ _ h)]
      exact (K.table_alt _).entry _ _
    · simp [Contacts.mask,h,mt (u j i) h]

def innerBlock (α : Structure I) (K : Form F V) :=
  matrixForm (masked_alt (ρ:=α.together) K (fun _ _ => Structure.symm))

def outerBlock (α : Structure I) (K : Form F V) :=
  matrixForm (masked_alt (ρ:=fun i j => ¬α.together i j) K (fun _ _ => mt Structure.symm))

open Classical in
theorem inner_at (i j : I) : (innerBlock α K).val (axis F i) (axis F j) =
    if α.together i j then K.val (axis F i) (axis F j) else 0 :=
  matrix_at _ _ _

open Classical in
theorem outer_at (i j : I) : (outerBlock α K).val (axis F i) (axis F j) =
    if ¬α.together i j then K.val (axis F i) (axis F j) else 0 :=
  by
    rw [outerBlock,matrix_at]
    by_cases d : α.together i j <;> simp [Contacts.mask,d]
    rfl

theorem form_ext (v : ∀ i j, K.val (axis F i) (axis F j) = H.val (axis F i) (axis F j)) :
    K = H := by
  apply Contacts.physical_unique
  ext i j
  exact v i j

theorem partition_block (α : Structure I) (K : Form F V) :
    (innerBlock α K).plus (outerBlock α K) = K := by
  apply form_ext
  intro i j
  change (innerBlock α K).val _ _ + (outerBlock α K).val _ _ = _
  rw [inner_at,outer_at]
  split <;> simp_all

theorem outer_legal (α : Structure I) (d : Legal p s K) : Legal p s (outerBlock α K) := by
  intro i j h
  rw [outer_at] at h
  split at h
  · exact d _ _ h
  · contradiction

theorem inner_legal (α : Structure I) (d : Legal p s K) : Legal p s (innerBlock α K) := by
  intro i j h
  rw [inner_at] at h
  split at h
  · exact d _ _ h
  · contradiction
end Spin

end NR53.Wedge
