import Rank2.Prime.ParityForm
import Rank2.Prime.ExponentReflect

/-! A homogeneous full-size minor supported on exactly half as many pairs
has a single monomial. Split the middle diagonal off over the fraction field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Pencil Exponent MvPolynomial

variable {n p m r : ℕ} {K L : Type} [Field K] [Field L]
    {a : Data n n m K} {s : Support m} {x : Fin m → K}

theorem split_det {T : Type} [Fintype T] [DecidableEq T]
    (h : Fintype.card T = r) (L : Matrix (Fin r) T K) (D : Matrix T T K)
    (R : Matrix T (Fin r) K) :
    (L * D * R).det = (L * R).det * D.det := by
  let e := (Fintype.equivFinOfCardEq h).symm
  have hl : L * D * R = L.submatrix id e * D.submatrix e e * R.submatrix e id := by
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    rfl
  have hr : L * R = L.submatrix id e * R.submatrix e id := by
    rw [Matrix.submatrix_mul_equiv]
    rfl
  rw [hl,hr,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_submatrix_equiv_self]
  ring

def pairWeights (s : Support m) (K : Type) [Field K] : Panel (Pick s) (Fld m K) :=
  diagonal fun i => coord K i.1.val

def digits (s : Support m) (i : Fin m) : ℕ := if s i then 2 else 0

def exponent (s : Support m) : Degree m := Finsupp.equivFunOnFinite.symm (digits s)

@[simp] theorem exponent_at (s : Support m) (i : Fin m) :
    exponent s i = digits s i := by simp [exponent]

theorem weights_det (s : Support m) (K : Type) [Field K] :
    (pairWeights s K).det = ∏ i, coord K i ^ exponent s i := by
  rw [pairWeights,Matrix.det_diagonal,Fintype.prod_prod_type,
    ← Fintype.prod_subtype_mul_prod_subtype (fun i => s i = true)]
  have h : (∏ j : {i // ¬s i = true}, coord K j.val ^ exponent s j.val) = 1 :=
    prod_eq_one fun j _ => by simp [digits,j.property]
  rw [h,mul_one]
  refine prod_congr rfl fun i _ => ?_
  simp [digits,i.property,pow_two]

theorem weights_factor (s : Support m) (K : Type) [Field K] :
    scales (generic s K) = slots s * pairWeights s K * (slots s)ᵀ := by
  have h : scales (generic s K) * slots s = slots s * pairWeights s K := by
    ext i j : 1
    rw [scales,pairWeights,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases he : i = slot s j
    · subst i
      simp [generic,slot,grow,j.1.property,slots,seat_at,coord,frac]
    · simp [slots,seat_at,he]
  rw [← h,Matrix.mul_assoc,slots_proj]
  exact scales_generic s K

theorem scaled_det (s : Support m) (hr : 2 * count s = r)
    (U : Matrix (Fin n) (Line m) (Fld m K)) (V : Matrix (Line m) (Fin p) (Fld m K))
    (I : Fin r → Fin n) (J : Fin r → Fin p) :
    ((U * scales (generic s K) * V).submatrix I J).det =
      ((U * active s * V).submatrix I J).det * ∏ i, coord K i ^ exponent s i := by
  rw [weights_factor,← slots_proj,← weights_det]
  let L := U * (slots s : Matrix (Line m) (Pair (Pick s)) (Fld m K))
  let R := (slots s)ᵀ * V
  have h₁ : U * (slots s * pairWeights s K * (slots s)ᵀ) * V = L * pairWeights s K * R := by
    simp only [L,R,Matrix.mul_assoc]
  have h₂ : U * (slots s * (slots s)ᵀ) * V = L * R := by
    simp only [L,R,Matrix.mul_assoc]
  rw [h₁,h₂,Matrix.submatrix_mul _ _ I id J Function.bijective_id,
    Matrix.submatrix_mul _ _ I id id Function.bijective_id,
    Matrix.submatrix_mul _ _ I id J Function.bijective_id]
  exact split_det ((slots_card s).trans hr) (L.submatrix I id) _ (R.submatrix id J)

end Rank2.Parity

