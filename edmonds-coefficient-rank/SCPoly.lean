import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.BigOperators.Fin

/-!
# Dense univariate polynomial buffers

The semantic map `poly` interprets a buffer in increasing order of powers.
The lemmas here expose every operation, including degree and zero testing,
as bounded scans and scalar calculations. The cost certificates use the
right sides of these identities.
-/

set_option autoImplicit false
noncomputable section
namespace BoundedRank.Scalar
open Polynomial

abbrev Coeff (K : Type) (d : ℕ) := Fin (d+1) → K
abbrev Fraction (K : Type) (d : ℕ) := Coeff K d × Coeff K d

variable {K : Type} [Field K] {d e : ℕ}

def buf (d : ℕ) (p : K[X]) : Coeff K d := fun i => p.coeff i.val

def poly (u : Coeff K d) : K[X] :=
  ∑ i : Fin (d+1), monomial i.val (u i)

theorem poly_bound (u : Coeff K d) : (poly u).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

/-- Coefficient fetch with zero padding outside the source range. -/
theorem poly_get (u : Coeff K d) (k : ℕ) :
    (poly u).coeff k = ∑ i : Fin (d+1), if i.val = k then u i else 0 := by
  simp only [poly,finset_sum_coeff,coeff_monomial]

@[simp] theorem poly_get_fin (u : Coeff K d) (k : Fin (d+1)) :
    (poly u).coeff k.val = u k := by
  rw [poly_get, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    exact if_neg (fun h => hi (Fin.ext h))
  · simp

@[simp] theorem buf_poly (u : Coeff K d) : buf d (poly u) = u := by
  funext i
  exact poly_get_fin u i

theorem poly_buf {p : K[X]} (hp : p.natDegree ≤ d) : poly (buf d p) = p := by
  ext k
  by_cases hk : k < d+1
  · exact poly_get_fin (buf d p) ⟨k,hk⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((poly_bound _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))]

@[simp] theorem poly_zero : poly (0 : Coeff K d) = 0 := by simp [poly]

@[simp] theorem poly_add (u v : Coeff K d) : poly (u+v) = poly u + poly v := by
  simp [poly, Finset.sum_add_distrib]

@[simp] theorem poly_neg (u : Coeff K d) : poly (-u) = -poly u := by
  simp [poly, Finset.sum_neg_distrib]

@[simp] theorem poly_sub (u v : Coeff K d) : poly (u-v) = poly u - poly v := by
  rw [sub_eq_add_neg,poly_add,poly_neg,sub_eq_add_neg]

def product (out : ℕ) (u : Coeff K d) (v : Coeff K e) : Coeff K out :=
  buf out (poly u * poly v)

theorem product_apply (out : ℕ) (u : Coeff K d) (v : Coeff K e) (k : Fin (out+1)) :
    product out u v k = ∑ i : Fin (d+1), ∑ j : Fin (e+1),
      if i.val+j.val = k.val then u i*v j else 0 := by
  simp only [product,buf,poly,Finset.sum_mul,Finset.mul_sum,finset_sum_coeff,
    monomial_mul_monomial,coeff_monomial]
  rw [Finset.sum_comm]

theorem poly_product (u : Coeff K d) (v : Coeff K e) :
    poly (product (d+e) u v) = poly u * poly v :=
  poly_buf (natDegree_mul_le_of_le (poly_bound _) (poly_bound _))

open scoped Classical in
def tailCount (u : Coeff K d) (k : ℕ) : ℕ :=
  ∑ i : Fin (d+1), if i.val < k then 0 else if u i = 0 then 0 else 1

theorem tail_zero_iff (u : Coeff K d) (k : ℕ) :
    tailCount u k = 0 ↔ poly u = 0 ∨ (poly u).natDegree < k := by
  classical
  rw [tailCount, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h
    by_cases hz : poly u = 0
    · exact .inl hz
    refine .inr (lt_of_not_ge fun hk => ?_)
    let i : Fin (d+1) := ⟨(poly u).natDegree, Nat.lt_succ_of_le (poly_bound _)⟩
    have hne : u i ≠ 0 := by
      rw [← poly_get_fin u i]
      exact leadingCoeff_ne_zero.mpr hz
    have hl : ¬i.val < k := Nat.not_lt.mpr hk
    simpa [hl,hne] using h i (Finset.mem_univ _)
  · intro h i _
    by_cases hi : i.val < k
    · simp [hi]
    have hu : u i = 0 := by
      rw [← poly_get_fin u i]
      rcases h with hz | hl
      · simp [hz]
      exact coeff_eq_zero_of_natDegree_lt (hl.trans_le (Nat.le_of_not_lt hi))
    simp [hu]

theorem tail_zero (u : Coeff K d) : tailCount u 0 = 0 ↔ poly u = 0 := by
  simp [tail_zero_iff]

/-- The number of positive thresholds no larger than the degree. -/
theorem degree_count (u : Coeff K d) :
    (poly u).natDegree =
      ∑ i : Fin (d+1), if tailCount u (i.val+1) = 0 then 0 else 1 := by
  classical
  have he (i : ℕ) : (if tailCount u (i+1) = 0 then 0 else 1 : ℕ) =
      if i < (poly u).natDegree then 1 else 0 := by
    simp only [tail_zero_iff]
    by_cases hz : poly u = 0
    · simp [hz]
    simp only [hz, false_or, Nat.lt_succ_iff]
    split <;> split <;> omega
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < (poly u).natDegree then (1 : ℕ) else 0),
    ← Finset.sum_filter]
  have hf : (Finset.range (d+1)).filter (fun i => i < (poly u).natDegree) =
      Finset.range (poly u).natDegree := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := poly_bound u
    omega
  simp [hf]

end BoundedRank.Scalar
