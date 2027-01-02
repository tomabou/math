import NR53.TwoPart

/-! A recursive coordinate projection. Vacuum readings after single-axis contractions separate the exterior algebra. -/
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

variable [DecidableEq I]

def project (A : Finset I) : V →ₗ[F] V where
  toFun x i := if i ∈ A then x i else 0
  map_add' := by intros; ext i; by_cases h : i ∈ A <;> simp [h]
  map_smul' := by intros; ext i; by_cases h : i ∈ A <;> simp [h]

theorem step {A : Finset I} {i : I} (e : i ∉ A) (x : D) :
    push (project (insert i A)) x = push (project A) x +
      basisElt F i * push (project A) (cut (coord F i) x) := by
  induction x using Wedge.induction with
  | scalar r => rw [CliffordAlgebra.contractLeft_algebraMap,map_zero,mul_zero,add_zero,
                    AlgHom.commutes,AlgHom.commutes]
  | add x y h g => rw [map_add,h,g,map_add,map_add,map_add,mul_add]; abel
  | left a x h =>
    have t : project (insert i A) x = project A x + coord F i x • axis F i := by
      ext j
      by_cases m : j = i
      · subst j; simp [project,e,axis,coord]
      · simp [project,m,axis]
    rw [map_mul,push_gen,t,map_add,map_smul,h,cut_gen,map_sub,map_smul,map_mul,map_mul,
        push_gen,add_mul,mul_add,mul_add,smul_mul_assoc,smul_mul_assoc,
        ← mul_assoc,← mul_assoc,basisElt,gen_self,zero_mul,smul_zero,add_zero,
        gen_swap,mul_sub,mul_smul_comm,neg_mul,mul_assoc]
    abel

theorem expand_empty (x : D) :
    push (project ∅) x = algebraMap F _ (vac x) := by
  induction x using Wedge.induction with
  | scalar r => rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_self_apply]
  | add x y h g => rw [map_add,h,g,map_add,map_add]
  | left a x h =>
    rw [map_mul,push_gen,show project ∅ x = 0 by ext; simp [project],map_zero,zero_mul,
        map_mul,vac_gen,zero_mul,map_zero]

theorem expand_univ [Fintype I] (x : D) :
    push (project univ) x = x := by
  induction x using Wedge.induction with
  | scalar r => rw [AlgHom.commutes]
  | add x y h g => rw [map_add,h,g]
  | left a x h => rw [map_mul,push_gen,show project univ x = x by ext; simp [project],h]

theorem separate [Fintype I] (H : D → Prop) (v : ∀ x, H x → vac x = 0)
    (u : ∀ i x, H x → H (cut (coord F i) x)) (a : D) (h : H a) : a = 0 := by
  suffices ∀ A : Finset I, ∀ x, H x → push (project A) x = 0 by
    rw [← expand_univ a,this _ _ h]
  intro A
  induction A using Finset.induction_on with
  | empty => intro x e; rw [expand_empty,v x e,map_zero]
  | @insert i A e ih =>
    intro x r
    rw [step e,ih x r,ih _ (u i x r),mul_zero,add_zero]

end Spin

end NR53.Wedge
