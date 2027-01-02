import NR53.Cancellation

/-! P.1.3. The oblique projection kills exactly the selected required
directions, fixes coordinates off the pivot rows, and subtracts only
required directions. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Prices.located
open Matrix Finset CrossInverse
variable {F : Type} [Field F] {r e : ℕ} {D : Prices r e} {P : Selection r}
  {K B : Matrix (Fin r) (Fin r) F} {x z : Fin r}
  (a : D.located K) (b : CrossInverse (D.face K) B)
include a b

theorem subtract : D.project K B = 1 - K * B * (D.lift K B)⁻¹ := by
  have eq : 1 - D.face K * B = D.lift K B - K * B := by rw [lift]; abel
  rw [Prices.project,eq,Matrix.sub_mul,Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (a.unit_lift b))]

theorem unchanged (p : Bipartite K P) (hx : x ∈ P) (y : Fin r) :
    D.project K B x y = (1 : Matrix (Fin r) (Fin r) F) x y := by
  have zero (j) : K x j = 0 := by
    by_contra u
    exact (p _ _ u).1 hx
  rw [a.subtract b,Matrix.mul_assoc]
  simp [Matrix.mul_apply,zero]

theorem vanish (hz : z ∈ used B) (x : Fin r) : (D.project K B * K) x z = 0 := by
  have idz (i) : (B * D.face K) i z = (1 : Matrix (Fin r) (Fin r) F) i z := by
    obtain ⟨j,nz⟩ := mem.mp hz
    exact b.exactCol _ _ nz _
  have eq : D.lift K B *ᵥ (D.face K).col z = K.col z := by
    have v : D.lift K B * D.face K = K * (B * D.face K) := by
      rw [lift,Matrix.sub_mul,Matrix.add_mul,b.cover,Matrix.one_mul,
        add_sub_cancel_left,Matrix.mul_assoc]
    funext j
    have t := congrArg (fun M : Matrix (Fin r) (Fin r) F => M j z) v
    change ∑ k, D.lift K B j k * D.face K k z = K j z
    simpa only [Matrix.mul_apply,idz,Matrix.one_apply,mul_ite,mul_zero,mul_one,
      Fintype.sum_ite_eq'] using t
  have ker : D.project K B *ᵥ K.col z = 0 := by
    rw [← eq,mulVec_mulVec,Prices.project,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (a.unit_lift b)),Matrix.mul_one]
    have q : (1-D.face K * B) * D.face K = 0 := by
      rw [Matrix.sub_mul,Matrix.one_mul,b.cover,sub_self]
    funext j
    exact congrArg (fun M : Matrix (Fin r) (Fin r) F => M j z) q
  exact congrFun ker x

omit a in
theorem row_zero (hx : x ∈ used Bᵀ) (j : Fin r) : D.project K B x j = 0 := by
  obtain ⟨z,hn⟩ := mem.mp hx
  have eq (y) : (D.face K * B) x y = (1 : Matrix (Fin r) (Fin r) F) x y :=
    b.exactRow z _ hn y
  rw [Prices.project,Matrix.mul_apply]
  simp only [Matrix.sub_apply,eq,sub_self,zero_mul,sum_const_zero]

theorem fixes {v : Fin r → F} (hz : ∀ i ∈ used Bᵀ, v i = 0) :
    D.project K B *ᵥ v = v := by
  have z : B *ᵥ v = 0 := by
    funext i
    change ∑ j, B i j * v j = 0
    apply sum_eq_zero
    intro j _
    by_cases u : B i j = 0
    · exact mul_eq_zero_of_left u _
    · rw [hz j (mem.mpr ⟨i,u⟩),mul_zero]
  have l : D.lift K B *ᵥ v = v := by
    rw [lift,Matrix.sub_mulVec,Matrix.add_mulVec,← mulVec_mulVec,← mulVec_mulVec,
      z,Matrix.mulVec_zero,Matrix.mulVec_zero,one_mulVec,add_zero,sub_zero]
  conv_lhs => rhs; rw [← l]
  rw [mulVec_mulVec,Prices.project,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (a.unit_lift b)),Matrix.mul_one,
    Matrix.sub_mulVec,one_mulVec,← mulVec_mulVec,z,Matrix.mulVec_zero,sub_zero]

end NR53.Prices.located
