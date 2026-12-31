import Rank2.Prime.ExponentExact

/-! The restricted reciprocal determinant is a single monomial. Evaluating it at
all ones would recover the exact coefficient, with the chosen row and column order. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Pencil Matrix MvPolynomial Finset

variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K}
  {s t : Support m} {P Q : Pol m K} {d e : Degree m}
  {I : Fin r ↪ Fin n} {J : Fin r ↪ Fin p} {y : Primal.Report n p m}

theorem multiplicities (hs : Optimal a y.2.1) (hr : r = Pencil.rank a (Support.all m))
    (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (ht : Optimal (input a y) t)
    (he : (border a y.2.1 t I J).det.coeff e ≠ 0) :
    e + digits y.2.1 t = twice m ∧
    (border a y.2.1 t I J).det.coeff e =
      (minor a (Support.all m) I J).coeff (digits y.2.1 t) := by
  have ⟨hee,he'⟩ := second_exact hI hJ ht he
  have hn' : (border a y.2.1 (Support.all m) I J).det.coeff e ≠ 0 := by rwa [hee]
  obtain ⟨d,heq,hc⟩ := (reciprocal ..).reflect hn'
  have hd : (minor a y.2.1 I J).coeff d ≠ 0 := by rwa [← hc]
  have h₁ := (first_exact hs hr hd).2
  have h₂ := (coeff_minor_ne a (Support.le_all y.2.1) I J d).mp hd
  have h₃ := (coeff_erase y.2.1 d (minor a (Support.all m) I J)).1 h₂.1
  rw [erase_minor a (Support.le_all y.2.1)] at h₃
  rw [← identify heq h₁ he']
  exact ⟨heq,hee.symm.trans (hc.trans h₃)⟩

theorem unique_term (hs : Optimal a y.2.1) (hr : r = Pencil.rank a (Support.all m))
    (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (hn : minor a y.2.1 I J ≠ 0) (ht : Optimal (input a y) t) :
    (border a y.2.1 t I J).det =
      monomial (twice m - digits y.2.1 t) ((minor a (Support.all m) I J).coeff (digits y.2.1 t)) := by
  obtain ⟨e,he⟩ := exists_coeff (second_nonzero hI hJ hn ht)
  obtain ⟨heq,hc⟩ := multiplicities hs hr hI hJ ht he
  have hsub : twice m - digits y.2.1 t = e := by rw [← heq,add_tsub_cancel_right]
  rw [hsub,← hc]
  apply MvPolynomial.ext
  intro f
  rw [coeff_monomial]
  by_cases hf : e = f
  · rw [hf,ite_eq_left rfl]
  · rw [ite_eq_right hf]
    by_contra h
    exact hf (add_right_cancel (heq.trans (multiplicities hs hr hI hJ ht h).1.symm))

theorem coefficient_value (hs : Optimal a y.2.1) (hr : r = Pencil.rank a (Support.all m))
    (hI : Primal.Names y.2.2.1 I) (hJ : Primal.Names y.2.2.2 J)
    (hn : minor a y.2.1 I J ≠ 0) (ht : Optimal (input a y) t) :
    eval (fun _ => 1) (border a y.2.1 t I J).det =
      (minor a (Support.all m) I J).coeff (digits y.2.1 t) := by
  rw [unique_term hs hr hI hJ hn ht,monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp

end Rank2.Exponent

