import NR53.TestPair

/-! P.4. Elementary alternating directions. In particular, the
identity J P J = a J uses no division by the characteristic. -/
set_option autoImplicit false
namespace NR53.Skew
open Matrix Finset
variable {F I U : Type} [Field F] [Fintype I]
  {A P J : Matrix I I F} {u v : I → F}

def biv (u v : I → F) := vecMulVec u v - vecMulVec v u

theorem outer_action (u v x : I → F) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

theorem biv_action (u v x : I → F) :
    biv u v *ᵥ x = (v ⬝ᵥ x) • u - (u ⬝ᵥ x) • v := by
  rw [biv,sub_mulVec,outer_action,outer_action]

theorem biv_alt (u v : I → F) : Alt (biv u v) := by
  intro x
  rw [biv_action,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,dotProduct_comm x u,dotProduct_comm x v,mul_comm,sub_self]

def Simple (J : Matrix I I F) := ∃ u v, J = biv u v

theorem Simple.alt (h : Simple J) : Alt J := by
  obtain ⟨u,v,rfl⟩ := h
  exact biv_alt _ _

theorem Alt.biv_loop (a : Alt P) (u v : I → F) :
    biv u v * P * biv u v = (v ⬝ᵥ P *ᵥ u) • biv u v := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,← mulVec_mulVec,smul_mulVec,biv_action u v x,
    mulVec_sub,mulVec_smul,mulVec_smul,biv_action]
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,a v,a u,a.skew u v]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Simple.loop (h : Simple J) (a : Alt P) : ∃ b : F, J*P*J = b • J := by
  obtain ⟨u,v,rfl⟩ := h
  exact ⟨_,a.biv_loop u v⟩

theorem Alt.pull (h : Alt A) {L : Type} [Fintype L] (f : L → I) :
    Alt (A.submatrix f f) := by
  classical
  let T : Matrix I L F := Matrix.of (fun i j => if i = f j then 1 else 0)
  have eq : Tᵀ*A*T = A.submatrix f f := by
    ext i j
    simp [Matrix.mul_apply,T]
  rw [← eq]
  exact h.congruence _

omit [Fintype I] in
theorem dot_separates {x : I → F} (ne : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! z
  exact ne (funext z)

end NR53.Skew
