import NR15.Tier.SvSharp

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


def Flat (M : Endo) := ∀ u : V, (M (u,0)).2 = 0

theorem flat_of (e : lower M = 0) : Flat M := by
  intro u
  have h := DFunLike.congr_fun e (u,0)
  exact congrArg Prod.snd h

theorem eigen (h : Guard M x) (e : Flat M) :
    ∃ c : F, M (firstVec x,0) = c • ((firstVec x,0):P) := by
  by_cases g : firstVec x = 0
  · exact ⟨0,by rw [g];simp;exact map_zero M⟩
  have r := h.first
  have d : M (firstVec x,0) = ((M (firstVec x,0)).1,0) := Prod.ext rfl (e _)
  rw [d] at r
  obtain ⟨a,t⟩ := parallel r g
  exact ⟨a,Prod.ext t (by rw [e];exact (smul_zero a).symm)⟩

def Eigen (g : Spin B) (M : Endo) (x : D) :=
  ∃ c : F, let p := cov (vac.toLinearMap.comp B.toLinearMap) x;
            M p = c • p

theorem prior (g : Spin B) (h : Guard M x) (e : Flat (shift g M)) : Eigen g M x := by
  obtain ⟨c,q⟩ := eigen (h.shift g) e
  rw [← cov_first,cov_natural g,shift_adj,← map_smul] at q
  exact ⟨c,adj_inj g q⟩

theorem nil (h : M (M p) = 0) {a : F} (k : M p = a • p) : M p = 0 := by
  rw [k] at h
  rw [map_smul] at h
  rcases smul_eq_zero.mp h with rfl | q
  · rwa [zero_smul] at k
  exact q

theorem eigen_proj (h : M (M p) = M p) {a : F} (k : M p = a • p) :
    M p = 0 ∨ ((LinearMap.id:Endo)-M) p = 0 := by
  rw [k,map_smul] at h
  by_cases z : a = 0
  · left;rw [k,z,zero_smul]
  right
  rw [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  exact (smul_right_injective _ z h).symm

def responseMap (f : D →ₗ[F] F) : D →ₗ[F] P where
  toFun := cov f
  map_add' := by
    intro x y
    apply coef_ext
    intro i
    rw [coef_cov,coef_add,coef_cov,coef_cov]
    simp [act,mul_add];ring
  map_smul' := by
    intro c x
    apply coef_ext
    intro i
    rw [coef_cov,coef_smul,coef_cov]
    simp [act,mul_add]

end NR15.Radius
