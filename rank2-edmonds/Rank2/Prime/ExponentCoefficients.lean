import Rank2.Prime.ExponentReflect

/-! Coefficient transport for a reciprocal determinant. The common denominator also
certifies that both polynomials have individual degrees at most two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Matrix MvPolynomial Finset

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {s t : Support m} {P Q : Pol m K} {d e : Degree m}

theorem Reversed.coefficient (h : Reversed P Q) (hd : P.coeff d ≠ 0) :
    (monomial (boundary P) 1 * Q).coeff (boundary P + twice m - d) = P.coeff d := by
  have hm := mem_support_iff.mpr hd
  rw [h.polynomial,coeff_sum,Finset.sum_eq_single_of_mem d hm]
  · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
  · intro f hf hne
    rw [coeff_monomial,ite_eq_right (fun he =>
      hne (tsub_inj_right (le_boundary hf) (le_boundary hm) he))]

theorem Reversed.ne (h : Reversed P Q) (hp : P ≠ 0) : Q ≠ 0 := by
  obtain ⟨d,hd⟩ := exists_coeff hp
  intro hq
  have hc := h.coefficient hd
  rw [hq,mul_zero] at hc
  exact hd (hc.symm.trans (by simp))

theorem Reversed.reflect (h : Reversed P Q) (he : Q.coeff e ≠ 0) :
    ∃ d : Degree m, e + d = twice m ∧ Q.coeff e = P.coeff d := by
  have hs : (monomial (boundary P) 1 * Q).coeff (boundary P + e) ≠ 0 := by
    rwa [coeff_monomial_mul,one_mul]
  rw [h.polynomial,coeff_sum] at hs
  obtain ⟨d,hd,hc⟩ := exists_ne_zero_of_sum_ne_zero hs
  have heq : boundary P + twice m - d = boundary P + e := by
    rw [coeff_monomial] at hc
    by_contra hx
    exact hc (ite_eq_right hx)
  have hm := h.coefficient (mem_support_iff.mp hd)
  rw [heq,coeff_monomial_mul,one_mul] at hm
  refine ⟨d,add_left_cancel (a := boundary P) ?_,hm⟩
  rw [← add_assoc,← heq,tsub_add_cancel_of_le (le_boundary hd)]

theorem Reversed.bound (h : Reversed P Q) (hd : P.coeff d ≠ 0) : d ≤ twice m := by
  have hc := h.coefficient hd
  rw [coeff_monomial_mul'] at hc
  by_cases hw : boundary P ≤ boundary P + twice m - d
  · have ht := add_le_add_left hw d
    rw [tsub_add_cancel_of_le (le_boundary (mem_support_iff.mpr hd))] at ht
    exact le_of_add_le_add_left ht
  rw [ite_eq_right hw] at hc
  exact (hd hc.symm).elim

end Rank2.Exponent

