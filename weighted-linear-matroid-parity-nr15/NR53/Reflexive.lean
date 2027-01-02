import NR53.TriProduct
import NR53.InverseCode

/-! A generalized inverse supported only on one column basis and
one row basis. These conditions suffice for simultaneous elimination.
The bases are obtained by two independent eliminations. -/
set_option autoImplicit false
namespace NR53
open Matrix Finset
variable {F : Type} [Field F] {m : ℕ} {E U V B : Matrix (Fin m) (Fin m) F}

structure LeftRows (E U : Matrix (Fin m) (Fin m) F) : Prop where
  cover : E * U * E = E
  exactCol : ∀ i j, U i j ≠ 0 → ∀ k, (U * E) k i = (1 : Matrix _ _ F) k i

structure CrossInverse (E B : Matrix (Fin m) (Fin m) F) : Prop extends LeftRows E B where
  exactRow : ∀ i j, B i j ≠ 0 → ∀ k, (E * B) j k = (1 : Matrix _ _ F) j k

theorem LeftRows.combine (a : LeftRows E U) (b : LeftRows Eᵀ V) :
    CrossInverse E (U * E * Vᵀ) := by
  have r : E * Vᵀ * E = E := by
    simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc] using congrArg transpose b.cover
  have left : E * (U * E * Vᵀ) = E * Vᵀ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,a.cover]
  have right : U * E * Vᵀ * E = U * E := by rw [Matrix.mul_assoc U,Matrix.mul_assoc U,r]
  refine ⟨⟨by rw [left,r],?_⟩,?_⟩
  · intro i j nz k
    rw [Matrix.mul_assoc,Matrix.mul_apply] at nz
    obtain ⟨l,_,h⟩ := exists_ne_zero_of_sum_ne_zero nz
    rw [right]
    exact a.exactCol _ _ (mul_ne_zero_iff.mp h).1 _
  · intro i j nz k
    rw [Matrix.mul_apply] at nz
    obtain ⟨l,_,h⟩ := exists_ne_zero_of_sum_ne_zero nz
    rw [left]
    have t := b.exactCol j l (mul_ne_zero_iff.mp h).2 k
    rw [← Matrix.transpose_transpose V] at t
    have eq : V * Eᵀ = (E * Vᵀ)ᵀ := by simp
    simpa only [transpose_transpose,eq,transpose_apply,Matrix.one_apply,eq_comm] using t

namespace CrossInverse

theorem transpose (a : CrossInverse E B) : CrossInverse Eᵀ Bᵀ := by
  refine ⟨⟨by simpa only [transpose_mul,Matrix.mul_assoc] using (congrArg Matrix.transpose a.cover),?_⟩,?_⟩
  · intro i j nz k
    rw [← transpose_mul,transpose_apply,a.exactRow _ _ nz]
    simp [Matrix.one_apply,eq_comm]
  · intro i j nz k
    rw [← transpose_mul,transpose_apply,a.exactCol _ _ nz]
    simp [Matrix.one_apply,eq_comm]

theorem label {L : Type} (a : CrossInverse E B) (f g : Fin m → L)
    (ok : ∀ x y, E x y ≠ 0 → f x = g y) (i j) (nz : B i j ≠ 0) : g i = f j := by
  classical
  let H := Matrix.of fun x y => if f x = g i then E x y else 0
  have eq : H = Matrix.of (fun x y => if g y = g i then E x y else 0) := by
    ext x y
    by_cases z : E x y = 0
    · simp [H,z]
    · simp only [H,of_apply,ok _ _ z]
  have left (x) : (B * H) i x = if g x = g i then (B*E) i x else 0 := by
    rw [eq]
    by_cases b : g x = g i <;> simp [Matrix.mul_apply,b]
  have right (x) : (H * B) x j = if f x = g i then (E*B) x j else 0 := by
    by_cases b : f x = g i <;> simp [Matrix.mul_apply,b,H]
  have s : (B * H * B) i j = B i j := by
    rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _)]
    · simp [left,a.exactCol _ _ nz]
    · intro k _ ne
      by_cases z : B k j = 0
      · simp [z]
      · simp [left,a.exactCol _ _ z,Ne.symm ne]
  rw [Matrix.mul_assoc,Matrix.mul_apply,sum_eq_single_of_mem j (mem_univ _)] at s
  · by_contra bad
    simp [right,Ne.symm bad,nz.symm] at s
  · intro k _ ne
    by_cases z : B i k = 0
    · simp [z]
    · simp [right,a.exactRow _ _ z,ne]

end CrossInverse
end NR53
