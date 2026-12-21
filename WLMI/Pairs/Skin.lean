import WLMI.Trials.BorderRate

/-!
# Paired matrices represented by two narrow factors

The blue column at j is the j-th unit vector minus x j times the red
column. The red matrix is X Y. Dense matrices below are specifications.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin
open Matrix Function WLMI.Flag Gauss Finset
variable {K ι ι' d : Type} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] [Fintype d] [DecidableEq d] {r n m : ℕ}

abbrev Data (K ι d : Type) := Matrix ι d K × Matrix d ι K × (ι → K)
abbrev Pack (K : Type) (n r : ℕ) := Data K (Fin n) (Fin r)

def red (A : Data K ι d) := A.1 * A.2.1
def view (A : Data K ι d) : Rep K ι :=
  Matrix.of fun i e => if e.2 then red A i e.1 else
    (1:Matrix ι ι K) i e.1 - A.2.2 e.1 * red A i e.1

@[simp] theorem view_red (A : Data K ι d) (i j : ι) : view A i (j,true) = red A i j := rfl
@[simp] theorem view_blue (A : Data K ι d) (i j : ι) :
    view A i (j,false) = (1 : Matrix ι ι K) i j - A.2.2 j * red A i j := rfl

def colors (A : Rep K ι) (b : Bool) : Matrix ι ι K := A.submatrix id (fun i => (i,b))

theorem gross_eq (A : Data K ι d) (y : ι → K) :
    gross (view A) y = 1 + A.1 * (A.2.1 * diagonal (y - A.2.2)) := by
  rw [← Matrix.mul_assoc]
  ext i j
  simp [gross,red,mul_diagonal]
  ring

theorem gross_id (A : Data K ι d) : gross (view A) A.2.2 = 1 := by simp [gross_eq]

theorem view_eq {A : Data K ι d} {B : Rep K ι} (h : red A = colors B true)
    (hg : gross B A.2.2 = 1) : view A = B := by
  ext i e
  obtain ⟨j,b⟩ := e
  cases b
  · have he := congrFun (congrFun hg i) j
    rw [view_blue,h,← he]
    change B i (j,false) + _ - A.2.2 j * B i (j,true) = _
    exact add_sub_cancel_right _ _
  · rw [view_red,h]; rfl

theorem gross_mul (B : Rep K ι) (P : Matrix ι ι K) (x : ι → K) :
    gross (P*B) x = P * gross B x := by
  ext i j
  simp only [gross,of_apply,mul_apply,mul_add,sum_add_distrib,mul_sum]
  congr 1; apply sum_congr rfl; intro _ _; ring

theorem colors_mul (B : Rep K ι) (P : Matrix ι ι K) (b : Bool) :
    colors (P*B) b = P * colors B b := rfl

theorem invert_through (X : Matrix ι d K) (Y : Matrix d ι K)
    (h : (1+X*Y).det ≠ 0) : (1+X*Y)⁻¹ * X = X * (1+Y*X)⁻¹ := by
  have hi : (1+Y*X).det ≠ 0 := by rwa [det_one_add_mul_comm]
  have ht : (1+X*Y)*X = X*(1+Y*X) := by rw [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  calc
    _ = (1+X*Y)⁻¹ * (X*(1+Y*X)) * (1+Y*X)⁻¹ := by
      rw [Matrix.mul_assoc _ (_*_),(Matrix.mul_assoc X _ _),
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi),Matrix.mul_one]
    _ = _ := by rw [← ht,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mul]

def renew (A : Data K ι d) (y : ι → K) : Data K ι d :=
  (A.1 * (1 + (A.2.1 * diagonal (y - A.2.2)) * A.1)⁻¹,A.2.1,y)

theorem renew_ok {A : Data K ι d} {y : ι → K} (h : (gross (view A) y).det ≠ 0) :
    view (renew A y) = (gross (view A) y)⁻¹ * view A := by
  apply view_eq
  · rw [colors_mul,gross_eq]
    rw [gross_eq] at h
    change _ = _ * (A.1 * A.2.1)
    rw [← Matrix.mul_assoc,invert_through A.1 _ h]; rfl
  · change gross _ y = _
    rw [gross_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]

def restrict (A : Data K ι d) (f : ι' → ι) : Data K ι' d :=
  (A.1.submatrix f id,A.2.1.submatrix id f,A.2.2 ∘ f)

theorem view_restrict (A : Data K ι d) {f : ι' → ι} (hf : Injective f) (i : ι') (e : Color ι') :
    view (restrict A f) i e = view A (f i) (f e.1,e.2) := by
  obtain ⟨j,b⟩ := e
  cases b
  · simp only [view_blue,one_apply,hf.eq_iff]; rfl
  · rfl

theorem view_label (A : Data K ι d) (e : ι' ≃ ι) :
    view (restrict A e) = label e (view A) := by ext i j; exact view_restrict _ e.injective _ _

variable {κ : Type} [Fintype κ] [DecidableEq κ]

end WLMI.Skin
