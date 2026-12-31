import Rank2.Merge.Minor

/-! The extra row and column supply one entry of the translated chart.
The same circuit supplies the denominator separately. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}
variable [DecidableEq K]

def extract (a : Chart 1 c u r K) (i : Slot u r) : Test c K :=
  (a.1,a.2.1 i,a.2.2.1 i,fun j => a.2.2.2 j i)
def simple (a : Base 1 c K) (v : K) : Test c K :=
  (a,v,fun _ => 0,fun _ => 0)
def denom (a : Base 1 c K) :=
  poly (val (Test.coefficients c) (simple a 1))
def numer (a : Chart 1 c u r K) (i : Slot u r) :=
  poly (val (Test.coefficients c) (extract a i))

theorem simple_at (a : Base 1 c K) (v t : K) :
    (poly (val (Test.coefficients c) (simple a v))).eval t = (Test.pivot a t).det * v := by
  rw [Test.compute,Test.form]
  have h0 : replicateRow Unit (fun _ : Block 1 c => (0:K)) = 0 := rfl
  simp only [simple,h0,Matrix.zero_mul,neg_zero,det_fromBlocks_zero₂₁,det_unique,of_apply]

theorem denom_at (a : Base 1 c K) (t : K) :
    (denom a).eval t = (Test.pivot a t).det := by
  rw [denom,simple_at,mul_one]

theorem denom_legal (a : Base 1 c K) (t : K) :
    (denom a).eval t ≠ 0 ↔ Legal a (fun _ => t) := by
  rw [denom_at,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det]
  rfl

theorem numer_at (a : Chart 1 c u r K) (i : Slot u r) {t : K}
    (ht : Legal a.1 (fun _ => t)) :
    (numer a i).eval t = (denom a.1).eval t * entries a (fun _ => t) i := by
  let _ : Invertible (Test.pivot a.1 t) := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp ht)
  rw [numer,Test.compute,Test.form,denom_at]
  simp only [extract,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,det_unique,
    Matrix.neg_mul,sub_neg_eq_add,Matrix.add_apply,of_apply]
  congr 1
  simp only [entries,Transfer.res,Test.pivot,← Matrix.mul_assoc,Matrix.mul_apply,of_apply,
    replicateRow_apply,replicateCol_apply]

omit [DecidableEq K] in
theorem delta_self (x : Fin s → K) : delta c x x = 0 := by simp [delta]

omit [DecidableEq K] in
theorem holds_self (a : Chart s c u r K) (ha : Nonzero a.2.1) :
    Holds a a.1.1 := by
  have e : entries a a.1.1 = a.2.1 := by
    funext j
    simp [entries,Transfer.res,delta_self]
  exact ⟨by simp [Legal,regular,delta_self],e.symm ▸ ha⟩

theorem chart_origin (a : Chart 1 c u r K) (i : Slot u r) :
    (numer a i).eval (a.1.1 0) = a.2.1 i := by
  have he : (fun _ : Fin 1 => a.1.1 0) = a.1.1 := by funext j; rw [Fin.eq_zero j]
  rw [numer_at a i (by rw [he]; simp [Legal,regular,delta_self]),denom_at]
  simp [entries,Test.pivot,he,Transfer.res,delta_self]

end Rank2.Merge
