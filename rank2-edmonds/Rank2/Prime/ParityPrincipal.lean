import Rank2.Prime.ParityIndependent

/-! A row basis of an alternating matrix automatically determines an
invertible principal minor. No extra structured pivoting is required. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {B D T R K : Type} [Field K] [DecidableEq B] [Fintype B] [Fintype D]
    {f : D → B} {s : B → Bool}

omit [DecidableEq B] [Fintype D] in
theorem keep_right [Fintype T] (A : Matrix D B K) (X : Matrix B B K) (Y : Matrix B T K)
    (h : (A * X).rank = X.rank) : (A * X * Y).rank = (X * Y).rank := by
  have hk : X.mulVecLin.ker = (A * X).mulVecLin.ker := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.ker_le_ker_comp ..
    · apply Nat.add_left_cancel (n := X.rank)
      have ha := (A * X).mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank,h] at ha
      exact X.mulVecLin.finrank_range_add_finrank_ker.trans ha.symm
  have hl : (A * X * Y).mulVecLin.ker = (X * Y).mulVecLin.ker := by
    rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul X Y,
      LinearMap.ker_comp,LinearMap.ker_comp,hk]
  have hm := (A * X * Y).mulVecLin.finrank_range_add_finrank_ker
  rw [hl] at hm
  exact Nat.add_right_cancel (hm.trans (X * Y).mulVecLin.finrank_range_add_finrank_ker.symm)

omit [DecidableEq B] [Fintype D] in
theorem principal {X : Matrix B B K} {r : ℕ} {l j : Fin r → B} (hx : Alt X)
    (hr : X.rank = r) (hd : (X.submatrix l j).det ≠ 0) : (X.submatrix l l).det ≠ 0 := by
  classical
  have ht : (X.submatrix j l).det ≠ 0 := by
    rw [← Matrix.det_transpose,Matrix.transpose_submatrix,hx.transpose]
    change (-(X.submatrix l j)).det ≠ 0
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hd
  have hf : ((seat l)ᵀ * X).rank = X.rank := by
    rw [seat_left]
    exact Nat.le_antisymm (Matrix.rank_submatrix_le ..)
      (hr.le.trans (minor_le (A := X.submatrix l id) (i := id) (j := j) hd))
  have hg : (X * seat l).rank = r := by
    rw [seat_right]
    exact Nat.le_antisymm ((Matrix.rank_submatrix_le ..).trans hr.le)
      (minor_le (A := X.submatrix id l) (i := j) (j := id) ht)
  have h := (keep_right _ _ (seat l) hf).trans hg
  rw [seat_left,seat_right] at h
  exact (full_iff_det _).mp h

end Rank2.Parity

