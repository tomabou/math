import NR53.ReadGrade
import NR53.PortSpec
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Connect the exterior construction with the shared-pivot
nonvanishing criterion. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {A : Matrix I I F}

omit [Fintype I] [DecidableEq I] in
theorem eval_first (f : Dual F (I → F)) (x : Ext F (I → F)) :
    f (firstVec x) = vac (cut f x) := by
  induction x using induction with
  | scalar r =>
    have a : firstVec (algebraMap F (Ext F (I → F)) r) = 0 := by
      ext i
      change vac (cut (coord F i) _) = 0
      rw [CliffordAlgebra.contractLeft_algebraMap,map_zero]
    rw [a,map_zero,CliffordAlgebra.contractLeft_algebraMap,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | left a x m =>
    rw [first_gen,map_smul,cut_gen,map_sub,map_mul,vac_gen,zero_mul,sub_zero,
      map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem dot_read (d z : I → F) (x : Ext F (I → F)) :
    z ⬝ᵥ response (dotProductEquiv F I d) x =
      sample (dotProductEquiv F I d) (dotProductEquiv F I z) 0 x := by
  rw [sample,zero_mul,zero_add,← dotProductEquiv_apply_apply,response,
    LinearMap.comp_apply,eval_first]

def matrixForm (h : Alt A) : Form F (I → F) where
  val :=
    { toFun := fun x => (dotProductEquiv F I x).comp A.mulVecLin
      map_add' := fun x y => by apply LinearMap.ext; intro v; simp
      map_smul' := fun a x => by apply LinearMap.ext; intro v; simp }
  alt := h

theorem model (h : Alt A) (f : J → I) :
    (matrixForm h).table (axis F ∘ f) = A.submatrix f f := by
  ext i j
  change axis F (f i) ⬝ᵥ A *ᵥ axis F (f j) = A (f i) (f j)
  rw [axis_dot]; exact dot_axis _ _

theorem on_axes (d : I → F) (f : J → I) :
    (dotProductEquiv F I d) ∘ (axis F ∘ f) = d ∘ f :=
  funext fun _i => dot_axis _ _

theorem read_word [Fintype J] [DecidableEq J] (h : Alt A) (d z : I → F) (f : J → I)
    {l : List J} (u : l.Nodup) (e : ∀ i, i ∈ l) :
    z ⬝ᵥ response (dotProductEquiv F I d) ((matrixForm h).C (word F (axis F ∘ f) l)) ≠ 0 ↔
    Test (A.submatrix f f) (d ∘ f) (z ∘ f) 0 := by
  rw [dot_read,Form.test _ _ _ _ _ u e,model,on_axes,on_axes]

end NR53.Wedge
