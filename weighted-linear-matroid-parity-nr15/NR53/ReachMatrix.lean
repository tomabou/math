import NR53.PrintSource

/-! The one-axis change and contraction form of an actual subtree operator before any ancestor is applied. -/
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

omit [DecidableEq I] [Fintype I] in
theorem vac_ne (u : B 1 = 1) : vac (B 1) ≠ 0 := by rw [u,map_one]; exact one_ne_zero

omit [DecidableEq I] in
theorem assembled_eq (v : Spin B) (u : B 1 = 1) :
    assembled (form B) (middle v (vac_ne u)) = B := by
  apply LinearEquiv.ext
  intro x
  change push (mat B) ((form B).C x) = B x
  exact (by simpa only [u,mul_one] using (factor v (vac_ne u) x).symm)

omit [DecidableEq I] in
theorem unit_gen (v : Spin B) (u : B 1 = 1) (x : I → F) :
    B (gen F x) = gen F (mat B x) := by
  rw [factor v (vac_ne u),Form.atom,push_gen,u,mul_one]

omit [DecidableEq I] in
theorem unit_mat (v : Spin B) (u : B 1 = 1) :
    mat (B.trans E) = (mat E).comp (mat B) := by
  apply LinearMap.ext
  intro x
  change (vac (E (B 1)))⁻¹ • firstVec (E (B (gen F x))) = _
  rw [u,unit_gen v u]
  rfl

theorem unit_form (v : Spin B) (u : B 1 = 1) (m : E 1 = 1) :
    form (B.trans E) = (form B).plus ((form E).pull (mat B)) := by
  apply form_ext
  intro x y
  rw [form_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,u,m,map_one,div_one,
    factor v (vac_ne u),u,mul_one,Form.expand,Form.atom,CliffordAlgebra.contractLeft_ι,
    map_add,map_mul,push_gen,push_gen,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
    map_add,map_smul,m,map_add,map_smul,map_one,smul_eq_mul,mul_one]
  change _ = (form B).val (axis F x) (axis F y) +
    (form E).val (mat B (axis F x)) (mat B (axis F y))
  rw [form_apply E,m,map_one,div_one,add_comm]

theorem Built.axis (m : Built r α π p s P₀ A₀) (x : I → F) :
    A₀ (gen F x) = gen F (mat A₀ x) := unit_gen m.operator m.confined.one x
end Spin

end NR53.Wedge
