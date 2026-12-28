import GMP.Panels.PfPivot

/-!
# Congruences of a binary symmetric matrix

For a simultaneous choice of one linear form per position the
determinant is multilinear over the binary field. The off-diagonal
choices of row and column maps cancel in transpose pairs.
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset Matrix

variable {V I J : Type} [DecidableEq I] [Fintype I] [Fintype V]

theorem expand_rows (C : Matrix I V Bit) (M : Matrix V I Bit) :
    (C * M).det = ∑ f : I → V, (∏ i, C i (f i)) * (M.submatrix f id).det := by
  let g := detRowAlternating (n := I) (R := Bit)
  have eq : C * M = Matrix.of fun i => ∑ x, C i x • M x := by
    ext i j
    simp only [mul_apply,of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [eq]
  change g.toMultilinearMap (fun i => ∑ x, C i x • M x) = _
  rw [MultilinearMap.map_sum g.toMultilinearMap (fun i x => C i x • M x)]
  apply sum_congr rfl
  intro f _
  rw [MultilinearMap.map_smul_univ g.toMultilinearMap (fun i => C i (f i)) (fun i => M (f i))]
  rfl

theorem diagonal_sum (A : I → I → Bit) (sym : ∀ x y, A x y = A y x) :
    ∑ x, ∑ y, A x y = ∑ x, A x x := by
  have eq (x) : ∑ y, A x y = (∑ y ∈ univ.erase x, A x y) + A x x :=
    (sum_erase_add _ _ (mem_univ x)).symm
  simp_rw [eq]
  rw [sum_add_distrib,cancel univ A sym,zero_add]

variable [DecidableEq V]

theorem expand_symmetric (C : Matrix I V Bit) (A : Matrix V V Bit) (sym : A.transpose = A) :
    (C * A * C.transpose).det =
      ∑ f : I → V, (∏ i, C i (f i)) * (A.submatrix f f).det := by
  let u (f : I → V) := ∏ i, C i (f i)
  let B (f g : I → V) := u f * (u g * (A.submatrix g f).det)
  have commute (f g) : B f g = B g f := by
    have eq : (A.submatrix g f).transpose = A.submatrix f g := by
      rw [transpose_submatrix,sym]
    unfold B
    rw [← det_transpose (A.submatrix g f),eq]
    ring
  have expand (f : I → V) :
      u f * ((A * C.transpose).submatrix f id).det = ∑ g, B f g := by
    have eq : ((A * C.transpose).submatrix f id).transpose = C * A.submatrix id f := by
      ext i j
      simp only [transpose_apply,submatrix_apply,id_eq,mul_apply]
      apply sum_congr rfl
      intro x _
      have s : A (f j) x = A x (f j) := congrFun (congrFun sym x) (f j)
      rw [s,mul_comm]
    rw [← det_transpose,eq,expand_rows,mul_sum]
    rfl
  rw [Matrix.mul_assoc,expand_rows]
  change (∑ f, u f * ((A * C.transpose).submatrix f id).det) = _
  simp_rw [expand]
  rw [diagonal_sum B commute]
  apply sum_congr rfl
  intro f _
  unfold B
  rw [← mul_assoc,show u f * u f = u f from (show ∀ z : Bit, z*z=z by decide) _]

end GMP.Panels.Pf
