import NR15.Pane.Equation

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}

def ren (u : IsUnit G) : (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toLinearMap := Matrix.toLin' Gᵀ
  invFun y := (G⁻¹)ᵀ *ᵥ y
  left_inv x := by
    change (G⁻¹)ᵀ *ᵥ (Gᵀ *ᵥ x) = _
    rw [mulVec_mulVec,← transpose_mul,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u),
      transpose_one,one_mulVec]
  right_inv y := by
    change Gᵀ *ᵥ ((G⁻¹)ᵀ *ᵥ y) = _
    rw [mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp u),
      transpose_one,one_mulVec]

theorem change_one (u : IsUnit G) (t : A₀ 1 = 1) :
    ((change (ren u)).trans A₀) 1 = 1 := by simp [t]

theorem renamed (u : IsUnit G) :
    mat ((change (ren u)).trans A₀) = Gauge.relabel (mat A₀) G := by
  apply LinearMap.ext
  intro x
  change (vac (A₀ (change (ren u) 1)))⁻¹ • firstVec (A₀ (change (ren u) (gen F x))) = _
  simp only [change_apply,map_one,push_gen]
  rfl

theorem table (u : IsUnit G) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :
    physical (form ((change (ren u)).trans A₀)) = transport G (physical (form A₀)) := by
  ext i j
  change (form ((change (ren u)).trans A₀)).val (axis F i) (axis F j) = _
  rw [form_apply]
  simp only [LinearEquiv.trans_apply,change_apply,map_one,map_mul,push_gen]
  change (form A₀).val (Gᵀ *ᵥ axis F i) (Gᵀ *ᵥ axis F j) = _
  rw [Contacts.coordinates]
  have y (J : Matrix (Fin n) (Fin n) F) : transport G J i j = axis F i ⬝ᵥ transport G J *ᵥ axis F j := by rw [axis_dot,Matrix.mulVec,dot_axis]
  conv => rhs; rw [y,transport,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]

end NR15.Sameness
