import NR53.RouteInside
import NR53.RouteSpan

/-! Factor a forest form at a merge or a lift, keeping the unprocessed boundary as a form. -/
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
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open scoped Classical
variable {Dₐ Dᵦ : Matrix I I F} {o o' : ℕ} {Δ : Set I}

variable {κ : Archive F I} {g : ℕ → Form F (I → F)} {a₀ a₁ m n : ℕ}
set_option linter.unusedSectionVars false

theorem forest_chain (H : Form F V) (A₀ : Op) (e : Spin A₁) (u : A₁ 1 = 1) :
    forestForm H (A₀.trans A₁) = forestForm (forestForm H A₁) A₀ := by
  apply form_ext
  intro i k
  simp only [forestForm,form_apply,LinearEquiv.trans_apply,pairing_apply,
    forestForm_vac H e u]

theorem forest_base (H : Form F V) :
    forestForm H (LinearEquiv.refl _ _) = H := by
  exact form_pairing H

theorem forest_step (H : Form F V) (e : Spin A₀) (u : A₀ 1 = 1) :
    forestForm H A₀ = (form A₀).plus (H.pull (mat A₀)) := by
  rw [forestForm,unit_form e u (by rw [pairing_apply,H.one]),form_pairing]

theorem forest_lift (H A : Form F V) (j : I) (v : V) (h : v j = 1) :
    forestForm H (liftAt A j v h) = A.plus (H.pull (rebase j v)) := by
  rw [forest_step _ (lift_spin _ _ _ _) (by
    simp only [liftAt,assembled,LinearEquiv.trans_apply,change_apply,pairing_apply,A.one,map_one]),
    form_lift,lift_mat]
  rfl

theorem forest_outside (H : Form F V) (e : Spin A₀) (u : Confined A₀ L)
    (x : i ∉ L) (y : k ∉ L) :
    (forestForm H A₀).val (axis F i) (axis F k) = H.val (axis F i) (axis F k) := by
  rw [forest_step _ e u.one]
  change physical (form A₀) i k + H.val (mat A₀ (axis F i)) (mat A₀ (axis F k)) = _
  rw [u.off x k,u.axis x,u.axis y,zero_add]
end Spin

end NR53.Wedge
