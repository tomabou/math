import Rank2.Internal.Faces

/-! Re-normalization at a numerical point. The update factors on a
row and column are compatible even if either index is the pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Transfer Pencil
open Bridge (spike)
open scoped Matrix

variable {m : ℕ} {K : Type} [Field K] {i j k r : Fin m}
    {x ρ : Fin m → K} {p s t : K} {A S C : Mid m K}
    {M D E : Mat2 K} {V : Set (Fin m)}

def normalize (D N E : Mat2 K) := D⁻¹ * N * E⁻¹
def face (A : Mid m K) (k : Fin m) : Cells m K :=
  fun i j => normalize (block A i k) (block A i j) (block A k j)

theorem Live.body (hi : Live A k i) (hj : Live A k j) :
    block A i k * face A k i j * block A k j = block A i j := by
  rw [face,normalize,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi.d),Matrix.one_mul,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hj.e),Matrix.mul_one]

theorem Live.solve (hi : Live A k i) (hj : Live A k j)
    (he : block A i k * M * block A k j = block A i j) : face A k i j = M := by
  rw [face,normalize,← he,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi.d),Matrix.one_mul,
    Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj.e),Matrix.mul_one]

theorem Hub.live (h : Hub A k) (hi : i ≠ k) : Live A k i :=
  ⟨by rw [h.right _ hi,Matrix.det_one]; exact one_ne_zero,
   by rw [h.left _ hi,Matrix.det_one]; exact one_ne_zero⟩

theorem Hub.face (h : Hub A k) (hi : i ≠ k) (hj : j ≠ k) :
    Star.face A k i j = block A i j :=
  (h.live hi).solve (h.live hj) (by rw [h.right _ hi,h.left _ hj,Matrix.one_mul,Matrix.mul_one])

theorem Aligned.bias_eq (hr : Aligned A k r) : block A r r = bias A r • 1 := hr.second.eq

theorem Aligned.pole (hr : Aligned A k r) (hs : regular A (scales (spike r t))) :
    1 - t * bias A r ≠ 0 := by
  have hh : IsUnit (1-block A r r * Site.probe t) := Site.regular_iff.mp hs
  have he : 1-block A r r * Site.probe t = (1-t*bias A r) • 1 := by
    rw [hr.bias_eq,Site.probe,Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_comm,sub_smul,one_smul]
  intro hz
  rw [he,hz,zero_smul] at hh
  exact not_isUnit_zero hh

theorem Aligned.little (hr : Aligned A k r) (hs : regular A (scales (spike r t))) :
    Site.little (block A r r) t = ratio t (bias A r) • 1 := by
  have hp := hr.pole hs
  have he : Resolves (block A r r) (Site.probe t) (ratio t (bias A r) • 1) := by
    constructor <;> rw [hr.bias_eq,Site.probe,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.one_mul,smul_smul,smul_smul,← add_smul] <;>
      congr 1 <;> unfold ratio <;> field_simp <;> ring
  exact he.res_eq

def liftAmt (A : Mid m K) (k r : Fin m) (t : K) :=
  gain A k r * ratio t (bias A r)

theorem Aligned.pos (hr : Aligned A k r) (hs : regular A (scales (spike r t))) (ht : t ≠ 0) :
    liftAmt A k r t ≠ 0 :=
  mul_ne_zero hr.gain_ne (div_ne_zero ht (hr.pole hs))

theorem Aligned.injective (hr : Aligned A k r) (hs : regular A (scales (spike r t)))
    (hs' : regular A (scales (spike r s))) (ht : t ≠ s) :
    liftAmt A k r t ≠ liftAmt A k r s :=
  fun he => ratio_ne (hr.pole hs) (hr.pole hs') ht (mul_left_cancel₀ hr.gain_ne he)

def tilt (x : K) (M : Mat2 K) := 1 + x • M

theorem Aligned.slide (hr : Aligned A k r) (hs : Resolves A (scales (spike r t)) S)
    (i j : Fin m) :
    block (advance A S) i j = block A i j +
      ratio t (bias A r) • (block A i r * block A r j) := by
  rw [displaced hs,hr.little hs.regular,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

theorem Aligned.into (hr : Aligned A k r) (hi : Live A k i)
    (hs : Resolves A (scales (spike r t)) S) :
    block (advance A S) i k = block A i k * tilt (liftAmt A k r t) (face A k i r) := by
  rw [hr.slide hs,← hi.body hr.toLive,Matrix.mul_assoc _ (block A k r) (block A r k),
    hr.direct,Matrix.mul_smul,Matrix.mul_one,smul_smul,mul_comm _ (gain A k r),
    tilt,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
  rfl

theorem Aligned.outof (hr : Aligned A k r) (hi : Live A k i)
    (hs : Resolves A (scales (spike r t)) S) :
    block (advance A S) k i = tilt (liftAmt A k r t) (face A k r i) * block A k i := by
  rw [hr.slide hs,← hr.toLive.body hi,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hr.direct,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,smul_smul,mul_comm _ (gain A k r),
    tilt,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]
  rfl

end Rank2.Internal.Star
