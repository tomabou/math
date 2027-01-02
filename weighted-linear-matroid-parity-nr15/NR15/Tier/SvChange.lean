import NR15.Tier.SvWindow
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

variable {W G : Matrix I I F} {C : Form F (I → F)} {R : (I → F) ≃ₗ[F] (I → F)}

theorem Window.move (h : Window s t W d) (r : ∀ x, Wᵀ *ᵥ R x = x) :
    Bound s t (adj (changed R)) d := by
  have z (x : V) : R x = (W⁻¹)ᵀ *ᵥ x := by
    have k := congrArg ((W⁻¹)ᵀ.mulVec) (r x)
    simpa only [mulVec_mulVec,← transpose_mul,h.forward,transpose_one,one_mulVec] using k
  have y (x : V) : R.symm x = Wᵀ *ᵥ x := by
    simpa only [LinearEquiv.apply_symm_apply] using (r (R.symm x)).symm
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ m <;>
    simp only [slot,coef,letter,adj_change,phase,Bool.false_eq_true,ite_false,ite_true,
      map_zero,Pi.zero_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearMap.zero_apply,ne_eq,not_true_eq_false] at m ⊢
  · change (R.symm (axis F i)) j ≠ 0 at m
    rw [y,Matrix.mulVec,dot_axis] at m
    have := h.front i j m
    omega
  rw [z,Matrix.mulVec,dot_axis] at m
  exact h.back j i m

theorem root_mat (g : Spin B) (b : B 1 = 1) (A : Form F V) :
    mat (B.trans (pairing A)) = mat B := by
  apply LinearMap.ext
  intro p
  change (vac ((B.trans (pairing A)) 1))⁻¹ •
    firstVec ((B.trans (pairing A)) (gen F p)) = _
  rw [LinearEquiv.trans_apply,b,pairing_apply,A.one,map_one,inv_one,one_smul,
    LinearEquiv.trans_apply,Spin.unit_gen g b,pairing_apply,A.atom,first_atom]

theorem root_one (b : B 1 = 1) (A : Form F V) : (B.trans (pairing A)) 1 = 1 := by
  rw [LinearEquiv.trans_apply,b,pairing_apply,A.one]

theorem switch_change (g : Spin B) (u : Spin E) (b : B 1 = 1) (v : E 1 = 1)
    (h : form B = form E) :
    B.symm.trans E = change ((middle g (vac_ne b)).symm.trans (middle u (vac_ne v))) := by
  conv => lhs; rw [← assembled_eq g b,← assembled_eq u v,h]
  apply LinearEquiv.ext
  intro x
  simp only [assembled,LinearEquiv.trans_apply,LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply]
  change push (mat E) (push (middle g (vac_ne b)).symm.toLinearMap x) = push ((mat E).comp (middle g (vac_ne b)).symm.toLinearMap) x
  induction x using Wedge.induction with
  | scalar => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add _ _ h g => rw [map_add,map_add,map_add,h,g]
  | left _ _ h => rw [map_mul,map_mul,map_mul,push_gen,push_gen,push_gen,h];rfl

end NR15.Radius
