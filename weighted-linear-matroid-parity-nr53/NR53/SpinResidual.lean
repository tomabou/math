import NR53.Spin
import NR53.WedgeRead

/-! Reading the one-particle and two-particle blocks of an operator. The nonzero vacuum coefficient makes its one-particle block invertible. -/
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

section

def mat (B : Op) : V →ₗ[F] V :=
  (vac (B 1))⁻¹ • firstVec.comp (B.toLinearMap.comp (gen F))

def form (B : Op) : Form F (I → F) where
  val :=
    { toFun x :=
        { toFun y := vac (B (gen F x * gen F y)) / vac (B 1)
          map_add' := by intros; simp [mul_add,add_div]
          map_smul' := by intros; simp [mul_div_assoc] }
      map_add' := by intros; ext; simp [add_mul,add_div]
      map_smul' := by intros; ext; simp [mul_div_assoc] }
  alt := by intro x; simp

theorem form_apply (B : Op) (x y : V) :
    (form B).val x y = vac (B (gen F x * gen F y)) / vac (B 1) := rfl

variable [Fintype I]

theorem pull_creator (h : Spin B) (x : V) :
    ∃ (u : V) (d : Dual F (I → F)), ∀ a, gen F x * B a = B (gen F u * a + cut d a) := by
  obtain ⟨⟨u,d⟩,g⟩ := h.reverse (x,0)
  refine ⟨u,d,fun a => ?_⟩
  simpa [act] using congrArg B (g (B a))

theorem creator (h : Spin B) (c : vac (B 1) ≠ 0) (x : V) :
    ∃ u, mat B u = x ∧ ∀ a, B (gen F u * a) =
        gen F x * B a + B (cut ((form B).val u) a) := by
  obtain ⟨u,d,g⟩ := pull_creator h x
  refine ⟨u,?_,?_⟩
  · have e : B (gen F u) = gen F x * B 1 := by simpa using (g 1).symm
    change (vac (B 1))⁻¹ • firstVec (B (gen F u)) = x
    rw [e,first_gen,inv_smul_smul₀ c]
  · have e : (form B).val u = -d := by
      ext y
      have r := congrArg vac (g (gen F y))
      rw [map_mul,vac_gen,zero_mul,map_add,map_add,CliffordAlgebra.contractLeft_ι,
          Algebra.algebraMap_eq_smul_one,map_smul,map_smul,smul_eq_mul] at r
      rw [form_apply,LinearMap.neg_apply,div_eq_iff c,neg_mul]
      exact eq_neg_of_add_eq_zero_left r.symm
    intro a
    rw [g,e,map_neg,LinearMap.neg_apply,map_neg,map_add,add_neg_cancel_right]

theorem mat_bij (h : Spin B) (c : vac (B 1) ≠ 0) : Function.Bijective (mat B) := by
  have s : Function.Surjective (mat B) := fun x =>
    (creator h c x).imp (fun _ r => r.1)
  exact ⟨LinearMap.injective_iff_surjective.mpr s,s⟩

theorem recur (h : Spin B) (c : vac (B 1) ≠ 0) (u : V) (a : D) :
    B (gen F u * a) = gen F (mat B u) * B a + B (cut ((form B).val u) a) := by
  obtain ⟨v,e,g⟩ := creator h c (mat B u)
  rw [(mat_bij h c).1 e] at g
  exact g a

end

/-! P.14.7 via conjugating creation by the inverse. Right multiplication by the image of the vacuum is the remaining factor. -/
section

theorem undo (A : Form F (I → F)) (x : V) (b : D) :
    (pairing A).symm (gen F x * b) =
      gen F x * (pairing A).symm b - cut (A.val x) ((pairing A).symm b) := by
  apply (pairing A).injective
  rw [LinearEquiv.apply_symm_apply,map_sub,pairing_apply,pairing_apply,A.expand,A.C_cut,
      ← pairing_apply,LinearEquiv.apply_symm_apply,add_sub_cancel_right]

variable [Fintype I]

theorem normalized (h : Spin B) (c : vac (B 1) ≠ 0) (b : D) :
    B ((pairing (form B)).symm b) = push (mat B) b * B 1 := by
  induction b using Wedge.induction with
  | scalar r =>
    have e : (pairing (form B)).symm (algebraMap F _ r) = algebraMap F _ r := by
      apply (pairing (form B)).injective
      rw [LinearEquiv.apply_symm_apply,pairing_apply,Form.scalar]
    rw [e,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,smul_mul_assoc,one_mul]
  | add x y g j => rw [map_add,map_add,g,j,map_add,add_mul]
  | left a x g =>
    rw [undo,map_sub,recur h c,add_sub_cancel_right,g,map_mul,push_gen,mul_assoc]

theorem factor (h : Spin B) (c : vac (B 1) ≠ 0) (a : D) :
    B a = push (mat B) ((form B).C a) * B 1 := by
  simpa only [← pairing_apply,LinearEquiv.symm_apply_apply] using
    normalized h c (pairing (form B) a)

theorem vac_factor (h : Spin B) (c : vac (B 1) ≠ 0) (a : D) :
    vac (B a) = vac ((form B).C a) * vac (B 1) := by
  rw [factor h c a,map_mul,vac_push]

def right (h : Spin B) (c : vac (B 1) ≠ 0) : Op :=
  ((change (LinearEquiv.ofBijective _ (mat_bij h c))).symm.trans
    (pairing (form B)).symm).trans B

theorem right_spin (h : Spin B) (c : vac (B 1) ≠ 0) : Spin (right h c) :=
  ((changed _).reverse.chain (paired _).reverse).chain h

theorem right_apply (h : Spin B) (c : vac (B 1) ≠ 0) (a : D) :
    right h c a = a * B 1 := by
  unfold right
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,normalized h c]
  let e := change (LinearEquiv.ofBijective _ (mat_bij h c))
  exact congrArg (· * B 1) (e.apply_symm_apply a)

end

end Spin

end NR53.Wedge
