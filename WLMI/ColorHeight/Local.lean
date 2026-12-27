import WLMI.Tensors.ProductInterface

/-! # Fixed alphabet arithmetic is definable by field operations alone

This second certificate for the fixed scalar programs is independent of
the costed implementation. Its expansion into the uniform expression is
paid once in the constants of the table generator.
-/
noncomputable section
namespace WLMI.Weave.ScalarExpr
open Function Finset Matrix
variable {K X : Type} {l n : ℕ}

theorem sum {f : X → R K l} (hf : ∀ i, ScalarExpr (f i)) (S : Finset X) :
    ScalarExpr (fun s => ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i u h ih =>
    simp only [sum_insert h]
    exact (hf _).add ih

theorem prod {f : X → R K l} (hf : ∀ i, ScalarExpr (f i)) (S : Finset X) :
    ScalarExpr (fun s => ∏ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .one
  | @insert i u h ih =>
    simp only [prod_insert h]
    exact (hf _).mul ih

theorem sign (u : ℤˣ) : ScalarExpr (fun s : Sample K l => ((u:ℤ) : s.w.El)) := by
  rcases Int.units_eq_one_or u with h|h
  · simp only [h,Units.val_one,Int.cast_one]; exact .one
  · simp only [h,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one]
    simp only [← zero_sub]
    exact ScalarExpr.zero.sub .one

variable {A : ∀ s : Sample K l, Matrix (Fin n) (Fin n) s.w.El}

theorem det (h : ∀ i j, ScalarExpr (fun s => A s i j)) :
    ScalarExpr (fun s => (A s).det) := by
  simp only [Matrix.det_apply']
  exact sum (f:=fun σ s => ((Equiv.Perm.sign σ:ℤ) : s.w.El) * ∏ i, A s (σ i) i)
    (fun σ => (sign _).mul (prod (f:=fun i s => A s (σ i) i) (fun i => h _ _) univ)) univ

theorem inverse (h : ∀ i j, ScalarExpr (fun s => A s i j)) (i j : Fin n) :
    ScalarExpr (fun s => (A s)⁻¹ i j) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
  refine (det h).inv.mul (det (A:=fun s => (A s).updateRow j (Pi.single i 1)) ?_)
  intro u v
  by_cases hu : u = j
  · subst u
    by_cases hv : v = i
    · subst v; simp only [updateRow_apply,ite_true,Pi.single_eq_same]; exact .one
    · simp only [updateRow_apply,ite_true,Pi.single_eq_of_ne hv]; exact .zero
  · simp only [updateRow_apply,hu,ite_false]
    exact h _ _

end WLMI.Weave.ScalarExpr
