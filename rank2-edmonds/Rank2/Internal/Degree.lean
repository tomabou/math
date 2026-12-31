import Rank2.Internal.Grid

/-! Two moving columns per coordinate.  We charge degree three for
the entries of the cleared resolvent, which suffices for grid tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil

variable {m n r : ℕ} {I J O K : Type} [Field K]
    {i : Fin m} {A : Matrix I J (Pol m K)} {B : Matrix J O (Pol m K)}

def Mdeg (i : Fin m) (A : Matrix I J (Pol m K)) (n : ℕ) : Prop :=
  ∀ p q, Bdeg i (A p q) n

theorem Mdeg.mono (h : Mdeg i A n) (d : n ≤ r) : Mdeg i A r :=
  fun p q => (h p q).mono d

theorem Mdeg.const (i : Fin m) (A : Matrix I J K) :
    Mdeg i (A.map MvPolynomial.C) 0 := fun _ _ => Bdeg.const _ _

theorem Mdeg.mul [Fintype J] (h : Mdeg i A n) (d : Mdeg i B r) : Mdeg i (A*B) (n+r) := by
  intro p q
  rw [Matrix.mul_apply]
  exact Bdeg.sum _ (fun j _ => (h p j).mul (d j q))

theorem Mdeg.smul {p : Pol m K} (h : Mdeg i A n) (d : Bdeg i p r) :
    Mdeg i (p • A) (r+n) := fun j k => d.mul (h j k)

theorem Mdeg.add {B : Matrix I J (Pol m K)} (h : Mdeg i A n) (d : Mdeg i B n) :
    Mdeg i (A+B) n := fun j k => (h j k).add (d j k)

theorem Bdeg.det [Fintype I] [DecidableEq I] {M : Matrix I I (Pol m K)} {w : I → ℕ}
    (h : ∀ p q, Bdeg i (M p q) (w q)) :
    Bdeg i M.det (∑ q, w q) := by
  rw [Matrix.det_apply']
  apply Bdeg.sum
  intro σ _
  have hc (u : ℤ) : Bdeg i (u : Pol m K) 0 := by
    rw [← map_intCast (MvPolynomial.C : K →+* Pol m K)]
    exact Bdeg.const _ _
  exact ((hc _).mul (Bdeg.prod (b := w) _ (fun j _ => h (σ j) j))).mono (by simp)

theorem Bdeg.adjugate [Fintype I] [DecidableEq I] {M : Matrix I I (Pol m K)} {w : I → ℕ}
    (h : ∀ p q, Bdeg i (M p q) (w q)) :
    Mdeg i M.adjugate (∑ q, w q) := by
  intro p q
  rw [Matrix.adjugate_apply]
  apply Bdeg.det (w := w)
  intro j k
  rw [Matrix.updateRow_apply,Pi.single_apply]
  split_ifs
  · exact Bdeg.one _
  · exact Bdeg.zero _
  · exact h _ _

def weight (i : Fin m) (q : Line m) : ℕ := if q.1 = i then 1 else 0

theorem sum_weight (i : Fin m) : ∑ q, weight i q = 2 := by
  unfold Line
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,weight,Finset.sum_add_distrib]
  simp

variable (i : Fin m) (C : Mid m K) (s : Support m) (t : Fin m → K)

def moving (C : Mid m K) (s : Support m) (t : Fin m → K) :=
  1-C.map MvPolynomial.C * scale (variableAt s t)

def den (C : Mid m K) (s : Support m) (t : Fin m → K) := (moving C s t).det

def cleared (C : Mid m K) (s : Support m) (t : Fin m → K) :=
  scale (variableAt s t) * (moving C s t).adjugate

theorem variable_degree (j : Fin m) :
    Bdeg i (variableAt s t j) (if j = i then 1 else 0) := by
  rw [variableAt]
  split
  · exact (Bdeg.coord _ _).sub (Bdeg.const _ _)
  · exact Bdeg.zero _

theorem moving_degree (p q : Line m) : Bdeg i (moving C s t p q) (weight i q) := by
  rw [moving,scale,Matrix.sub_apply,Matrix.one_apply,Matrix.mul_diagonal]
  apply Bdeg.sub
  · split
    · exact Bdeg.one _
    · exact Bdeg.zero _
  · exact ((Bdeg.const (n := 0) _ _).mul (variable_degree i s t _)).mono (by simp [weight])

theorem den_degree : Bdeg i (den C s t) 2 := by
  simpa only [sum_weight,den] using Bdeg.det (moving_degree i C s t)

theorem cleared_degree : Mdeg i (cleared C s t) 3 := by
  have hX : Mdeg i (scale (variableAt s t)) 1 := by
    intro p q
    rw [scale,Matrix.diagonal_apply]
    split
    · exact (variable_degree i s t _).mono (by split <;> omega)
    · exact Bdeg.zero _
  have h := hX.mul (Bdeg.adjugate (moving_degree i C s t))
  simpa only [sum_weight,cleared] using h

theorem polynomial_degree (a : Left m K) (b : Right m K) :
    Mdeg i (polynomial a C b s t) 3 := by
  have h := ((Mdeg.const i a).mul (cleared_degree i C s t)).mul (Mdeg.const i b)
  simpa only [cleared,moving,polynomial,numerator,Matrix.mul_assoc] using h

end Rank2.Internal
