import Rank2.Large.Slice

/-! The true Schur complement and the two endpoint quotients.
Only the inner matrix is changed by the numerical pivot. The left
and right endpoint projections use the original input columns/rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Matrix Transfer Compress Module
variable {I J T K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
  {L : Matrix I T K} {R : Matrix T J K} {S C X U V : Matrix T T K}
  {F : Matrix I J K} {Q : Matrix J I K} {M : Matrix I I K} {N : Matrix J J K}
  {W : Finset T} {Y : Finset I} {Z : Finset J}

omit [Fintype T] in
theorem Supported.transpose (h : Supported W S) : Supported W Sᵀ :=
  fun i j hi => h j i hi.symm

omit [Fintype I] in
theorem Supported.range (h : Supported W S) (L : Matrix I T K) (R : Matrix T J K) :
    (L*S*R).mulVecLin.range ≤ space L W := by
  rw [on_rows_restrict L (fun i hi j => h i j (.inl hi)),space_range,Matrix.mul_assoc]
  exact mul_range _ _

omit [Fintype J] in
theorem Supported.rows (h : Supported W S) (L : Matrix I T K) (R : Matrix T J K) :
    (L*S*R)ᵀ.mulVecLin.range ≤ space Rᵀ W := by
  rw [Matrix.transpose_mul,Matrix.transpose_mul,← Matrix.mul_assoc]
  exact h.transpose.range _ _

omit [Fintype J] in
theorem Supported.left (h : Supported W S) (hm : Chart M Y (space L W)) :
    M*L*S = 0 := by
  rw [Matrix.mul_assoc]
  ext i j
  have hx : (L*S).col j ∈ space L W := by
    classical
    have hh := h.range L (1 : Matrix T T K)
    rw [Matrix.mul_one] at hh
    exact hh (cols_range j)
  exact congrFun (show (M*(L*S)).col j = 0 by
    rw [col_mul_eq_mulVec_col,hm.kills _ hx]) i

omit [Fintype I] in
theorem Supported.right (h : Supported W S) (hn : Chart N Z (space Rᵀ W)) :
    S*R*Nᵀ = 0 := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    ← Matrix.mul_assoc,h.transpose.left hn,Matrix.transpose_zero]

theorem Supported.endL (h : Supported W S) (hm : Chart M Y (space L W)) :
    M * Compress.left (L*S*R) Q (moveL C S L) = M*L := by
  have he : M * (L*S*R) = 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.left hm,Matrix.zero_mul]
  rw [Compress.left,Matrix.mul_sub,← Matrix.mul_assoc M (L*S*R),he,Matrix.zero_mul,sub_zero,
    moveL,Matrix.mul_add,← Matrix.mul_assoc M,← Matrix.mul_assoc,h.left hm,
    Matrix.zero_mul,add_zero]

theorem Supported.endR (h : Supported W S) (hn : Chart N Z (space Rᵀ W)) :
    Compress.right (L*S*R) Q (moveR C S R) * Nᵀ = R*Nᵀ := by
  have he : L*S*R*Nᵀ = 0 := by
    rw [Matrix.mul_assoc L,Matrix.mul_assoc L,h.right hn,Matrix.mul_zero]
  rw [Compress.right,Matrix.sub_mul,Matrix.mul_assoc _ (L*S*R),he,Matrix.mul_zero,sub_zero,
    moveR,Matrix.add_mul,Matrix.mul_assoc C,Matrix.mul_assoc C,h.right hn,
    Matrix.mul_zero,add_zero]

def inner (C S : Matrix T T K) (L : Matrix I T K) (R : Matrix T J K) (Q : Matrix J I K) :=
  advance C S - moveR C S R*Q*moveL C S L

def residue (C S U : Matrix T T K) (L : Matrix I T K) (R : Matrix T J K)
    (Q : Matrix J I K) :=
  Compress.left (L*S*R) Q (moveL C S L) * U * Compress.right (L*S*R) Q (moveR C S R)

theorem through (h : Supported W S) (hm : Chart M Y (space L W))
    (hn : Chart N Z (space Rᵀ W)) :
    M * residue C S U L R Q * Nᵀ = (M*L)*U*(R*Nᵀ) := by
  rw [residue,← Matrix.mul_assoc M,← Matrix.mul_assoc M,h.endL hm,Matrix.mul_assoc,
    h.endR hn]

theorem projected_nonzero (h : Supported W S) (hm : Chart M Y (space L W))
    (hn : Chart N Z (space Rᵀ W)) (hx : (M*L)*U*(R*Nᵀ) ≠ 0) :
    residue C S U L R Q ≠ 0 := by
  intro he
  apply hx
  rw [← through (C := C) (Q := Q) h hm hn,he,Matrix.mul_zero,Matrix.zero_mul]

theorem projection_bound (A : Matrix I J K) (M : Matrix I I K) :
    A.rank ≤ (M*A).rank + finrank K (LinearMap.ker M.mulVecLin) := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_mul,LinearMap.range_comp]
  exact dim_kernel_loss _ _

theorem projected_bound [DecidableEq T] (h : Supported W S) (hm : Chart M Y (space L W))
    (hn : Chart N Z (space Rᵀ W)) :
    (residue C S U L R Q).rank ≤ ((M*L)*U*(R*Nᵀ)).rank + 2*W.card := by
  let A := residue C S U L R Q
  have hl := projection_bound A M
  have hr := projection_bound (M*A)ᵀ N
  have ht : N*(M*A)ᵀ = (M*A*Nᵀ)ᵀ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [ht,Matrix.rank_transpose] at hr
  have he : M*A*Nᵀ = (M*L)*U*(R*Nᵀ) := through h hm hn
  rw [hm.kernel] at hl
  rw [Matrix.rank_transpose,he,hn.kernel] at hr
  have h₁ : finrank K (space L W) ≤ W.card := (cols L).size _
  have h₂ : finrank K (space Rᵀ W) ≤ W.card := (cols Rᵀ).size _
  change A.rank ≤ _
  omega

end Rank2.Large
