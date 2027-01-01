import WLMI.Height.Dense
import WLMI.Uniformity.TwinFlag

/-!
# Executable support and rank tests

The totalized inverse of a singular matrix is zero. For a low rank
change I + X Y it suffices to inspect X and the transformed X, including
the case X = 0. These tests use only the existing bounded language.
-/
noncomputable section
namespace WLMI.Height.Test
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Model WLMI.Model.Build

variable {K X Y : Type} [Field K] [DecidableEq K] {n m r t u : ℕ}

def zero (D : Mat K n r) := Reduce.every (fun i => Reduce.every (fun j => decide (D i j = 0)))

theorem zero_iff (D : Mat K n r) : zero D = true ↔ D = 0 := by
  simp [zero, Reduce.every_true]
  exact ⟨Matrix.ext,fun h i j => by rw [h]; rfl⟩

def zeroCode : Build K (@zero K _ _ n r) (100*(n+1)*(r+1)) := by
  apply Build.limit
  · unfold zero
    apply Reduce.everyCode
    apply Reduce.everyCode
    apply isZero
    chrom
  · norm_num; ring_nf; omega

/-- A transformed nonzero panel cannot vanish under an invertible map. -/
def image (U V : Mat K n r) := if zero V then zero U else true

def imageCode : Build K (fun z : Mat K n r × Mat K n r => image z.1 z.2)
    (220*(n+1)*(r+1)) := by
  apply Build.limit
  · exact branch ((atom .snd).seq zeroCode) ((atom .fst).seq zeroCode) (atom .yes)
  · rw [max_eq_left (by omega)]; ring_nf; omega

theorem image_iff (U V : Mat K n r) : image U V = true ↔ (V = 0 → U = 0) := by
  simp [image,zero_iff,imp_iff_not_or]

theorem image_inv (M : Sq K n) : image (1 : Sq K n) M⁻¹ = true ↔ M.det ≠ 0 := by
  rw [image_iff]
  constructor
  · intro h hz
    have he := h (Matrix.nonsing_inv_apply_not_isUnit M (by rw [hz]; simp))
    have ht : M = 0 := by calc M = M * 1 := (Matrix.mul_one _).symm
                               _ = 0 := by rw [he,Matrix.mul_zero]
    rw [ht,← he,det_one] at hz
    exact one_ne_zero hz
  · intro h hz
    rw [← Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h),hz,Matrix.mul_zero]

theorem image_iff_regular (X : Mat K n r) (Y : Mat K r n) :
    image X (X * (1+Y*X)⁻¹) = true ↔ (1+X*Y).det ≠ 0 := by
  rw [image_iff,Matrix.det_one_add_mul_comm]
  constructor
  · intro h hz
    have hi := Matrix.nonsing_inv_apply_not_isUnit (1+Y*X) (by rw [hz]; simp)
    have hx := h (by rw [hi,Matrix.mul_zero])
    simp [hx] at hz
  · intro h hx
    calc
      X = X * (1+Y*X)⁻¹ * (1+Y*X) := by
        rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.mul_one]
      _ = 0 := by rw [hx,Matrix.zero_mul]

def checked (p : X → Bool) (f : X → Y) (x : X) := if p x then Option.some (f x) else none

def checkedCode {p : X → Bool} {f : X → Y} (P : Build K p u) (F : Build K f t) :
    Build K (checked p f) (u+t+3) := by
  apply Build.limit
  · exact branch P (Build.some F) (atom .nil)
  · omega

theorem checked_iff {p : X → Bool} {f : X → Y} {x : X} {y : Y} :
    checked p f x = some y ↔ p x = true ∧ f x = y := by simp [checked]


def rankCode (U : Build K (fun M : Sq K n => M⁻¹) t) :
    Build K (fun M : Sq K n => decide (M.det ≠ 0)) (500*(n+1)^2+t) := by
  apply Build.limit
  · apply Build.equal (f:=fun M : Sq K n => image 1 M⁻¹)
    · exact (pair eyeCode U).seq imageCode
    · intro M
      exact Bool.eq_iff_iff.mpr ((image_inv M).trans (by simp))
  · ring_nf; omega

def entry (x : K) (p q : ℝ) := if decide (x = 0) then true else decide (q ≤ p)

theorem entry_iff (x : K) (p q : ℝ) :
    entry x p q = true ↔ (x ≠ 0 → q ≤ p) := by
  by_cases h : x = 0 <;> simp [entry,h]

def upper (A : Mat K n m) (p : Wt n) (q : Wt m) :=
  Reduce.every fun i => Reduce.every fun j => entry (A i j) (p i) (q j)

theorem upper_iff (A : Mat K n m) (p : Wt n) (q : Wt m) :
    upper A p q = true ↔ Upper A p q := by
  simp only [upper, Reduce.every_true, entry_iff]
  rfl

def upperCode : Build K (fun z : Mat K n m × Wt n × Wt m => upper z.1 z.2.1 z.2.2)
    (200*(n+1)*(m+1)) := by
  apply Build.limit
  · unfold upper entry
    apply Reduce.everyCode
    apply Reduce.everyCode
    apply branch
    · apply isZero; chrom
    · exact atom .yes
    · apply rle <;> chrom
  · norm_num; ring_nf; omega

def family (A : Family K n) (p : Wt n) (q : Price n) :=
  Reduce.every fun i => Reduce.every fun j =>
    entry (A i (j,false)) (p i) (q (j,false)) && entry (A i (j,true)) (p i) (q (j,true))

theorem family_iff (A : Family K n) (p : Wt n) (q : Price n) :
    family A p q = true ↔ Upper A p q := by
  simp only [family, Reduce.every_true, Bool.and_eq_true,entry_iff]
  constructor
  · rintro h i ⟨j,_|_⟩
    · exact (h i j).1
    · exact (h i j).2
  · exact fun h i j => ⟨h i (j,false),h i (j,true)⟩

def familyCode : Build K (fun z : Family K n × Wt n × Price n => family z.1 z.2.1 z.2.2)
    (500*(n+1)^2) := by
  apply Build.limit
  · unfold family entry
    apply Reduce.everyCode
    apply Reduce.everyCode
    apply Reduce.both
    · apply branch
      · apply isZero; chrom
      · exact atom .yes
      · apply rle <;> chrom
    · apply branch
      · apply isZero; chrom
      · exact atom .yes
      · apply rle <;> chrom
  · norm_num; ring_nf; omega

end WLMI.Height.Test
end
