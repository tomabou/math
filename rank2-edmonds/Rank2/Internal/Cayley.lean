import Rank2.Internal.Basic
import Mathlib.Tactic.FinCases

/-! Eliminate words with more than two copies of the same block by
Cayley-Hamilton and its polarization, with no division by two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

variable {K : Type} [Field K]
abbrev Mat2 (K : Type) := Matrix (Fin 2) (Fin 2) K

def tr2 (A : Mat2 K) : K := A 0 0 + A 1 1

theorem cayley (A : Mat2 K) : A * A = tr2 A • A - A.det • (1 : Mat2 K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,tr2] <;> ring

theorem polar (A B : Mat2 K) :
    A * B + B * A = tr2 A • B + tr2 B • A +
      (tr2 (A * B) - tr2 A * tr2 B) • (1 : Mat2 K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,tr2] <;> ring

variable {m : ℕ} {a : Left m K} {C : Mid m K} {b : Right m K} {i j : Fin m}

theorem Single.third (h : Single a C b i) : triple a C b i i i = 0 := by
  rw [triple, Matrix.mul_assoc _ (block C i i) (block C i i),cayley]
  simp only [Matrix.mul_sub, Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,
    Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply]
  change _ • hit a C b i i - _ • direct a b i = 0
  simp [h.first,h.second]

theorem quad_start (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m) :
    quadruple a C b i i i j =
      tr2 (block C i i) * triple a C b i i j - (block C i i).det * hit a C b i j := by
  rw [quadruple, Matrix.mul_assoc (row a i) (block C i i),cayley]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem quad_end (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m) :
    quadruple a C b j i i i =
      tr2 (block C i i) * triple a C b j i i - (block C i i).det * hit a C b j i := by
  rw [quadruple, Matrix.mul_assoc _ (block C i i) (block C i i),cayley]
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem Single.fourth (h : Single a C b i) : quadruple a C b i i i i = 0 := by
  simp [quad_start, h.third, h.second]

theorem Single.middle (h : Single a C b i) (j : Fin m) :
    quadruple a C b i i j i + quadruple a C b i j i i =
      tr2 (block C i i) * triple a C b i j i := by
  have e := congrArg (fun M => (row a i * M * col b i) () ())
    (polar (block C i i) (block C i j * block C j i))
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, ← Matrix.mul_assoc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e
  change quadruple a C b i i j i + quadruple a C b i j i i =
    _ * triple a C b i j i + _ * hit a C b i i + _ * direct a b i at e
  simpa [h.first,h.second] using e

theorem Single.iiij (h : Single a C b i) (h2 : mixed a C b i j = 0)
    (h3 : cubic a C b i j = 0) :
    quadruple a C b i i i j + quadruple a C b i i j i +
      quadruple a C b i j i i + quadruple a C b j i i i = 0 := by
  rw [quad_start, quad_end, add_assoc _ (quadruple a C b i i j i),h.middle]
  unfold cubic at h3
  unfold mixed at h2
  linear_combination (tr2 (block C i i)) * h3 - (block C i i).det * h2

end Rank2.Internal
