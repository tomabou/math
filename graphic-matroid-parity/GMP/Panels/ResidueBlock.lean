import GMP.Panels.ResidueRows
import GMP.Panels.PfPrincipal

namespace GMP.Panels.Residue

open Matrix Finset Sum

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix X X Bit} {u : I → X} {v w : J → X}

open UMP.HI.Face.Stair.Direct

theorem sub_col (reg : (A.submatrix u u).det ≠ 0) (x : X) (j : I) :
    (∑ i, left A u x i * A (u i) (u j)) = A x (u j) := by
  have c : left A u * A.submatrix u u = A.submatrix id u := by
    rw [left,Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr reg),Matrix.mul_one]
  have eq := congrFun (congrFun c x) j
  rw [Matrix.mul_apply] at eq
  exact eq

theorem sub_two (reg : (A.submatrix u u).det ≠ 0)
    (p q : I) (y : X) (l r : Bit)
    (decompose : ∀ i, A (u i) y = l * A (u i) (u p) + r * A (u i) (u q)) (x : X) :
    after A u x y = A x y - l * A x (u p) - r * A x (u q) := by
  calc
    _ = A x y - (l * (∑ i, left A u x i * A (u i) (u p)) +
        r * (∑ i, left A u x i * A (u i) (u q))) := by
      rw [after_apply,mul_sum,mul_sum,← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [decompose,mul_add,mul_left_comm _ l,mul_left_comm _ r]
    _ = _ := by rw [sub_col reg,sub_col reg,sub_add_eq_sub_sub]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem skew_eq (s : ∀ x y, A x y = A y x) {p : I → X} {q : J → X}
    (lo : ∀ i j, A (p i) (p j) = 0) (hi : ∀ i j, A (q i) (q j) = 0) :
    A.submatrix (Sum.elim p q) (Sum.elim p q) = skew (A.submatrix p q) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact lo i j
  · rfl
  · change A (q i) (p j) = -A (p j) (q i)
    rw [s]
    exact (show ∀ x : Bit, x = -x by decide) _
  exact hi i j

theorem skew_criterion (s : ∀ x y, A x y = A y x) {p q : I → X}
    (lo : ∀ i j, A (p i) (p j) = 0) (hi : ∀ i j, A (q i) (q j) = 0) :
    (A.submatrix (Sum.elim p q) (Sum.elim p q)).det ≠ 0 ↔ (A.submatrix p q).det ≠ 0 := by
  rw [skew_eq s lo hi,skew_square]

end GMP.Panels.Residue
