import GMP.Panels.Residue

namespace GMP.Panels.Residue

open Matrix Finset Sum

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix X X Bit} {u : I → X} {v w : J → X}


theorem evaluated (reg : (A.submatrix u u).det ≠ 0) (x : X) (j : I) :
    (∑ i, left A u x i * A (u i) (u j)) = A x (u j) := by
  have eq : left A u * A.submatrix u u = A.submatrix id u := by
    rw [left,Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr reg),Matrix.mul_one]
  exact congrArg (fun F : Matrix X I Bit => F x j) eq

theorem left_vanish (reg : (A.submatrix u u).det ≠ 0) {x : X} {i j : I}
    (off : A x (u j) = 0) (hit : A (u i) (u j) = 1)
    (unique : ∀ k, A (u k) (u j) ≠ 0 → k = i) : left A u x i = 0 := by
  have e := evaluated reg x j
  rw [off,sum_eq_single i] at e
  · simpa only [hit,mul_one] using e
  · exact fun k _ diff => mul_eq_zero_of_right _ (not_not.mp (mt (unique k) diff))
  simp

omit [DecidableEq J] in
theorem test_columns (reg : (A.submatrix u u).det ≠ 0) {x y : X}
    (e : J → X) (a : J → Bit) (represented : ∀ j, ∃ i, u i = e j)
    (tests : ∀ i, left A u x i ≠ 0 → A (u i) y = ∑ j, a j * A (u i) (e j)) :
    after A u x y = A x y + ∑ j, a j * A x (e j) := by
  have eq (i : I) : left A u x i * A (u i) y =
      ∑ j, a j * (left A u x i * A (u i) (e j)) := by
    by_cases z : left A u x i = 0
    · simp [z]
    rw [tests _ z,mul_sum]
    exact sum_congr rfl fun _ _ => by ac_rfl
  rw [after_apply,show ∀ a b : Bit, a-b=a+b by decide]
  simp only [eq]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  obtain ⟨i,hi⟩ := represented j
  rw [← hi,← mul_sum,evaluated reg]

end GMP.Panels.Residue
