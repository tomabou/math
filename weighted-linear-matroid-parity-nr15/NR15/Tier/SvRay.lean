import NR15.Tier.SvFirst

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


theorem hit (a : I) (x : D) : (coord F a) (response (coord F a) x) = 0 := by
  rw [response,LinearMap.comp_apply,eval_first,CliffordAlgebra.contractLeft_contractLeft,map_zero]

theorem flip_gen (a : I) (v : V) :
    flip F a (gen F v) = (coord F a) v • (1:D) + basisElt F a * gen F v := by
  rw [flip_apply,CliffordAlgebra.contractLeft_ι,add_comm,Algebra.algebraMap_eq_smul_one]

theorem focus_flip (a : I) (x : D) :
    flip F a (focus a x) = gen F (firstVec (flip F a x)) := by
  have e : firstVec (flip F a x) = vac x • axis F a + response (coord F a) x := by
    rw [flip_apply,map_add,basisElt,first_gen];rfl
  apply (flip F a).injective
  rw [flip_twice,e,flip_gen,map_add,map_smul,hit]
  have k : coord F a (axis F a) = 1 := by simp [coord,axis]
  rw [k,smul_eq_mul,mul_one,add_zero,map_add,map_smul,mul_add,mul_smul_comm,
    basisElt,gen_self,smul_zero,zero_add,focus_def]

theorem star_vac (a : I) : firstVec (flip F a (1:D)) = axis F a := by
  simp [basisElt]

theorem star_arm (e : b ≠ a) : firstVec (flip F a (basisElt F b * basisElt F a)) = -axis F b := by
  have h := response_pair (coord F a) (axis F b) (axis F a)
  rw [flip_apply,map_add,basisElt,basisElt,first_gen,map_mul,vac_gen,zero_mul,zero_smul,zero_add]
  change response (coord F a) _ = _
  rw [h]
  simp [coord,axis,Pi.single_apply,e,e.symm]

end NR15.Radius
