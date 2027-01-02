import NR53.RepairSupport

/-! The alternating rank-two term is removed before the local move and restored afterwards. This identity retains the full child-internal table, including in characteristic two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
open Matrix Finset Skew
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I]
  {P Q R : I → ℤ} {D G K M : Matrix I I F} {x y : I → F} {i j : I} {a b : ℤ}

theorem transport_comp (D G K : Matrix I I F) :
    transport G (transport D K) = transport (G*D) K := by
  simp [transport,Matrix.transpose_mul,Matrix.mul_assoc]

theorem transport_one (K : Matrix I I F) :
    transport 1 K = K := by simp [transport]

theorem transport_biv (D : Matrix I I F) (x y : I → F) :
    transport D (biv x y) = biv (D *ᵥ x) (D *ᵥ y) := by
  simp only [transport,biv,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,Matrix.vecMul_transpose]

theorem transport_sub (D K M : Matrix I I F) :
    transport D (K-M) = transport D K - transport D M := by
  simp only [transport,Matrix.mul_sub,Matrix.sub_mul]

theorem restore (D K : Matrix I I F) (x y : I → F) :
    transport D (K - biv x y) + biv (D *ᵥ x) (D *ᵥ y) = transport D K := by
  rw [transport_sub,transport_biv,sub_add_cancel]

theorem biv_safe (u : Above P x a) (v : Above P y b) (p : 0 ≤ a+b) :
    Safe P (biv x y) := by
  intro i j g
  by_contra! l
  apply g
  have z (i j : I) (e : P i + P j < 0) : x i * y j = 0 := by
    by_cases h : x i = 0
    · simp [h]
    by_cases k : y j = 0
    · simp [k]
    exact ((not_lt.mpr (p.trans (add_le_add (u i h) (v j k)))) e).elim
  rw [biv,Matrix.sub_apply,Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,z i j l,
    mul_comm,z j i (by omega),sub_self]

theorem transport_alt (d : Matrix I I F) (g : Alt K) : Alt (transport d K) := by
  simpa [transport] using g.congruence dᵀ

end NR53.Repair
