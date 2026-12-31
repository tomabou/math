import Rank2.Prime.ParityPrincipal

/-! A full-size inverse with identity on the unselected coordinates implements
a principal inverse without having to compact the row mask. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset

variable {B D T R K : Type} [Field K] [DecidableEq B] [Fintype B] [Fintype D]
    {f : D → B} {s : B → Bool}
    [DecidableEq D] {X : Matrix B B K}

def pad (s : B → Bool) (X : Matrix B B K) := proj s * X * proj s + (1 - proj s)

omit [DecidableEq D] [Fintype D] in
theorem pad_at (s : B → Bool) (X : Matrix B B K) (i j : B) :
    pad s X i j = if s i && s j then X i j else if s i then 0 else if i = j then 1 else 0 := by
  rw [pad,Matrix.add_apply,proj,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    cases hs : s i <;> simp [switch,hs]
  · cases hi : s i <;> cases hj : s j <;> simp [switch,h,hi,hj]

omit [DecidableEq D] in
theorem pad_mul (hf : Function.Injective f) (hs : ∀ i, s i = true ↔ ∃ d, f d = i)
    (X : Matrix B B K) : pad s X * seat f = seat f * X.submatrix f f := by
  have he : ∀ d, s (f d) = true := fun d => (hs _).mpr ⟨d,rfl⟩
  rw [pad,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,seat_keep he,
    sub_self,add_zero,← seat_proj hf hs,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (seat f)ᵀ,
    seat_left,seat_right]
  rfl

omit [DecidableEq D] [Fintype D] in
theorem pad_diff (s : B → Bool) (X : Matrix B B K) :
    pad s X * (1 - proj s) = 1 - proj s := by
  rw [pad,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,proj_square,
    sub_self,Matrix.mul_zero,zero_add,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_one,proj_square,sub_self,sub_zero]

theorem pad_det (hf : Function.Injective f) (hs : ∀ i, s i = true ↔ ∃ d, f d = i)
    (hd : (X.submatrix f f).det ≠ 0) : (pad s X).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse
      (B := seat f * (X.submatrix f f)⁻¹ * (seat f)ᵀ + (1 - proj s))
  rw [Matrix.mul_add,pad_diff,← Matrix.mul_assoc,← Matrix.mul_assoc,pad_mul hf hs,
    Matrix.mul_assoc _ (X.submatrix f f),Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.mul_one,seat_proj hf hs,add_sub_cancel]

theorem pad_pull (hf : Function.Injective f) (hs : ∀ i, s i = true ↔ ∃ d, f d = i)
    (hd : (X.submatrix f f).det ≠ 0) :
    (pad s X)⁻¹ * seat f = seat f * (X.submatrix f f)⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr (pad_det hf hs hd)
  calc
    _ = (pad s X)⁻¹ * (pad s X * (seat f : Matrix B D K) * (X.submatrix f f)⁻¹) := by
      rw [pad_mul hf hs,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
        Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]

theorem probe_pad (hf : Function.Injective f) (hs : ∀ i, s i = true ↔ ∃ d, f d = i)
    (hd : (X.submatrix f f).det ≠ 0) (V : Matrix B T K) :
    probe (pad s X) (proj s * V) = probe (X.submatrix f f) (V.submatrix f id) := by
  have hv : proj s * V = seat f * V.submatrix f id := by
    rw [← seat_proj hf hs,Matrix.mul_assoc,seat_left]
  rw [hv,probe,probe,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pad s X)⁻¹,
    pad_pull hf hs hd,Matrix.mul_assoc,← Matrix.mul_assoc (seat f)ᵀ,
    ← Matrix.mul_assoc (seat f)ᵀ,seat_ortho hf,
    Matrix.one_mul]
  simp only [Matrix.mul_assoc]

end Rank2.Parity

