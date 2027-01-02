import NR15.Tier.WireRun

/-! Exposed trial columns can be recovered by a low-rank solve.
The number of changed coordinates is bounded by the number of
installed wires, irrespective of the number of ordinary pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
variable {F I E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {W : I → I → F} {H : Matrix I E F} {D : Matrix E I F}

theorem regular_of_columns (a : Function.Injective (extend W : (I → F) →ₗ[F] (I → F))) :
    Regular (Matrix.of W) := by
  rw [regular_iff,← Matrix.isUnit_transpose,← regular_iff]
  intro x y
  apply a
  rw [map_zero,← y]
  funext i
  simp only [extend,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    mulVec,dotProduct,transpose_apply,of_apply]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem small_regular (a : Regular (1 + H * D)) : Regular (1 + D * H) := by
  intro x y
  have k : H *ᵥ x = 0 := by
    apply a
    rw [add_mulVec,one_mulVec,← mulVec_mulVec,← mulVec_add]
    rw [add_mulVec,one_mulVec,← mulVec_mulVec] at y
    rw [y,mulVec_zero]
  rw [add_mulVec,one_mulVec,← mulVec_mulVec,k,mulVec_zero,add_zero] at y
  exact y

theorem woodbury {x : I → F} {z : E → F} (a : (1 + D * H) *ᵥ z = D *ᵥ x) :
    (1 + H * D) *ᵥ (x - H *ᵥ z) = x := by
  rw [add_mulVec,one_mulVec,← mulVec_mulVec] at a
  rw [add_mulVec,one_mulVec,← mulVec_mulVec,mulVec_sub,← a,add_sub_cancel_right,sub_add_cancel]

theorem expose {z : I → F} (x : I → F) :
    z ⬝ᵥ extend W x = Matrix.of W *ᵥ z ⬝ᵥ x := by
  change z ⬝ᵥ (∑ i, x i • W i) = _
  rw [dotProduct_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [dotProduct_smul,smul_eq_mul,mul_comm,dotProduct_comm]
  rfl

end NR15.Tier.Study
