import FastLDMI.Frontier.Good

/-!
# A basis row added at the distinguished coordinate

All updates use the sparse form I + e_b rᵀ with r_b = 0. Its inverse
is the same addition with the opposite sign.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}
variable {r : V → K}

def fork (b : V) (r : V → K) := 1 + vecMulVec (Star.unitVec K b) r

omit [Fintype V] in
theorem fork_cell (b : V) (r : V → K) (i j : V) :
    fork b r i j = (if i = j then 1 else 0) + (if b = i then r j else 0) := by
  simp [fork,vecMulVec_apply,one_apply,Star.delta,ite_mul]

theorem fork_mv (b : V) (r x : V → K) :
    fork b r *ᵥ x = x + (r ⬝ᵥ x) • Star.unitVec K b := by
  ext j
  rw [fork,add_mulVec,one_mulVec,vecMulVec_mulVec]
  simp

theorem fork_back (b : V) (r x : V → K) :
    (fork b r)ᵀ *ᵥ x = x + x b • r := by
  ext j
  rw [fork,transpose_add,transpose_one,transpose_vecMulVec,add_mulVec,one_mulVec,
    vecMulVec_mulVec,Star.unit_dot]
  simp [mul_comm]

theorem fork_inverse (h : r b = 0) : (fork b r)⁻¹ = fork b (-r) := by
  apply Matrix.inv_eq_right_inv
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,fork_mv,fork_mv,dotProduct_add,dotProduct_smul,Star.dot_unit b r,h,
    smul_zero,add_zero,neg_dotProduct,neg_smul,one_mulVec]
  simp

theorem fork_unit (h : r b = 0) : IsUnit (fork b r).det := by
  apply unit_iff.mpr
  intro x z
  rw [fork_mv] at z
  have d := congrArg (fun t => r ⬝ᵥ t) z
  simp only [dotProduct_add,dotProduct_smul,Star.dot_unit,h,smul_zero,add_zero,
    dotProduct_zero] at d
  rwa [d,zero_smul,add_zero] at z

theorem fork_compatible (z : r b = 0) (e : ∀ i, r i ≠ 0 → q b ≤ q i) :
    Compatible q q (fork b r) := by
  refine ⟨fork_unit z,?_,rfl⟩
  intro i j n
  rw [fork_cell] at n
  by_cases h : i = j
  · rw [h]
  by_cases k : b = i
  · subst i
    exact e _ (fun w => n (by simp [h,w]))
  · simp [h,k] at n

theorem spoke_mv (b : V) (r x : V → K) :
    spoke b (-r) *ᵥ x = (r ⬝ᵥ x) • Star.unitVec K b - x b • r := by
  ext i
  rw [spoke,sub_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,Star.unit_dot,neg_dotProduct]
  simp [mul_comm]
  ring

end
end FastLDMI.Polar.Frontier
