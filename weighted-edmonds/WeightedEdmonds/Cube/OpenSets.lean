import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Matrix.Adjugate
import WeightedEdmonds.Cube.Minors

/-!
# Deterministic specialization on a finite grid

The argument uses symbolic values for the yet-unspecialized coordinates.
Every step uses only a univariate root bound, also over a finite base field.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.GridSearch

open MvPolynomial

variable {σ K R : Type*} [Fintype σ] [CommRing K] [CommRing R]

section Slice

variable [DecidableEq σ]

/-- Freeze every variable except one. -/
def slice (φ : K →+* R) (i : σ) (w : σ → R) (f : MvPolynomial σ K) :
    Polynomial R :=
  ∑ d ∈ f.support, Polynomial.C
    (φ (coeff d f) * ∏ j ∈ Finset.univ.erase i, w j ^ d j) * Polynomial.X ^ d i

theorem slice_degree (φ : K →+* R) (i : σ) (w : σ → R)
    {f : MvPolynomial σ K} {b : ℕ} (hf : ∀ d ∈ f.support, d i ≤ b) :
    (slice φ i w f).natDegree ≤ b := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hf d hd)

theorem eval_slice (φ : K →+* R) (i : σ) (w : σ → R)
    (f : MvPolynomial σ K) (x : R) :
    (slice φ i w f).eval x = eval₂Hom φ (Function.update w i x) f := by
  change Polynomial.evalRingHom x (slice φ i w f) =
    eval₂ φ (Function.update w i x) f
  rw [slice,map_sum,eval₂_eq']
  apply Finset.sum_congr rfl
  intro d _
  simp only [Polynomial.coe_evalRingHom,Polynomial.eval_mul_X_pow,Polynomial.eval_C]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self,mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

end Slice

/-- Any nonzero polynomial has a nonzero specialization on a product grid
with more than b elements per side, for individual degree at most b. -/
theorem finite_grid [IsDomain K] {f : MvPolynomial σ K} (hne : f ≠ 0)
    (s : Finset K) {b : ℕ} (hb : b < s.card)
    (hf : ∀ d ∈ f.support, ∀ i, d i ≤ b) :
    ∃ x : σ → K, (∀ i, x i ∈ s) ∧ eval x f ≠ 0 := by
  classical
  by_contra! hzero
  have hs : ∀ U : Finset σ, ∀ w : σ → MvPolynomial σ K,
      (∀ i ∉ U, ∃ a ∈ s, w i = C a) → eval₂Hom C w f = 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro w hw
      choose a ha he using fun i => hw i (Finset.notMem_empty i)
      have hcomp : eval₂Hom C w = C.comp (eval a) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp
        · intro i
          simp [he]
      rw [hcomp,RingHom.comp_apply,hzero a ha,map_zero]
    | @insert i U hi ih =>
      intro w hw
      let v : s → MvPolynomial σ K := fun a => C a.1
      have hv : Function.Injective v :=
        (MvPolynomial.C_injective (σ := σ) (R := K)).comp Subtype.val_injective
      have hroot : ∀ a : s, (slice C i w f).eval (v a) = 0 := by
        intro a
        rw [eval_slice]
        apply ih
        intro j hj
        by_cases he : j = i
        · subst j
          exact ⟨a.1,a.2,Function.update_self _ _ _⟩
        · rw [Function.update_of_ne he]
          exact hw j (by simp [he,hj])
      have hdeg : (slice C i w f).natDegree < Fintype.card s := by
        rw [Fintype.card_coe]
        exact lt_of_le_of_lt (slice_degree C i w (fun d hd => hf d hd i)) hb
      have hsl := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hv hroot hdeg
      have he := eval_slice C i w f (w i)
      rw [hsl,Polynomial.eval_zero,Function.update_eq_self] at he
      exact he.symm
  apply hne
  exact (eval₂_eta f).symm.trans (hs Finset.univ X (by simp))

end WeightedCube.GridSearch

end

/-!
# Degrees of the maximal-minor guards

The inner polynomial variables are the coordinates of z. The outer
variables encode monomials in the arguments of the restricted polynomials
and in the independent noises. A common denominator is tracked by
homogenizing every test row to the same degree B.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.GuardDegree

open MvPolynomial

variable {σ τ J T K : Type*} [Field K]

section MatrixDegree

variable [Fintype J] [DecidableEq J]

theorem determinant (M : Matrix J J (MvPolynomial σ K)) {d : ℕ}
    (hd : ∀ j k, totalDegree (M j k) ≤ d) :
    totalDegree M.det ≤ Fintype.card J * d := by
  classical
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro e _
  apply (totalDegree_mul _ _).trans
  have hC (z : ℤ) : totalDegree (z : MvPolynomial σ K) = 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial σ K),totalDegree_C]
  rw [hC,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hd (e j) j)

/-- Replacing one row by a unit vector does not increase the degree bound. -/
theorem adjugate (M : Matrix J J (MvPolynomial σ K)) {d : ℕ}
    (hd : ∀ j k, totalDegree (M j k) ≤ d) (i j : J) :
    totalDegree (M.adjugate i j) ≤ Fintype.card J * d := by
  rw [Matrix.adjugate_apply]
  apply determinant
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact hd a b

end MatrixDegree

section Bound

/-- Bound on the inner total degree of every outer coefficient. -/
def Bounded (b : ℕ) (f : MvPolynomial τ (MvPolynomial σ K)) : Prop :=
  ∀ d, totalDegree (coeff d f) ≤ b

variable {m n : ℕ} {f g : MvPolynomial τ (MvPolynomial σ K)}

theorem Bounded.mono (hf : Bounded m f) (h : m ≤ n) : Bounded n f :=
  fun d => (hf d).trans h

theorem bounded_one : Bounded 0 (1 : MvPolynomial τ (MvPolynomial σ K)) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs <;> simp

theorem bounded_C {a : MvPolynomial σ K} (ha : totalDegree a ≤ n) :
    Bounded n (C a : MvPolynomial τ (MvPolynomial σ K)) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs <;> simp [ha]

theorem Bounded.add (hf : Bounded n f) (hg : Bounded n g) : Bounded n (f+g) := by
  intro d
  rw [coeff_add]
  exact (totalDegree_add _ _).trans (max_le (hf d) (hg d))

theorem Bounded.mul (hf : Bounded m f) (hg : Bounded n g) : Bounded (m+n) (f*g) := by
  classical
  intro d
  rw [coeff_mul]
  apply totalDegree_finsetSum_le
  intro ab _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hf _) (hg _))

theorem bounded_sum (s : Finset J) (u : J → MvPolynomial τ (MvPolynomial σ K))
    (hu : ∀ j, Bounded n (u j)) : Bounded n (∑ j ∈ s, u j) := by
  intro d
  rw [coeff_sum]
  exact totalDegree_finsetSum_le fun j _ => hu j d

theorem Bounded.pow (hf : Bounded m f) (n : ℕ) : Bounded (n*m) (f^n) := by
  induction n with
  | zero => rw [zero_mul,pow_zero]; exact bounded_one
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.mul hf

theorem bounded_product (s : Finset J) (a : J → ℕ) (u : J → MvPolynomial τ (MvPolynomial σ K))
    (hu : ∀ j, Bounded n (u j)) :
    Bounded ((∑ j ∈ s, a j) * n) (∏ j ∈ s, u j ^ a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,zero_mul,Finset.prod_empty]; exact bounded_one
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,add_mul,Finset.prod_insert hj]
    exact ((hu j).pow (a j)).mul ih

end Bound

section Numerators

end Numerators

end WeightedCube.GuardDegree

end

/-!
# A polynomial certificate and a finite numerical center

If a basis of the original space has individual degree at most d, a
single nonzero minor of individual degree at most d times the dimension
suffices. This gives a deterministic product grid in any field with
enough available elements.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.OpenTest

open MvPolynomial Minor

section Coefficients

variable {J I σ K : Type*} [Field K] [Fintype J]

/-- Use the selected coefficient positions as columns. -/
def matrix {R : Type*} [CommRing R] (p : J → MvPolynomial σ R)
    (q : I → (σ →₀ ℕ)) : Matrix J I R :=
  Matrix.of fun j i => coeff (q i) (p j)

/-- The selected coefficient positions separate all scalar combinations. -/
def Separates (p : J → MvPolynomial σ K) (D : (σ →₀ ℕ) → Prop) : Prop :=
  ∀ c : J → K, (∀ d, D d → coeff d (∑ j, c j • p j) = 0) → ∀ j, c j = 0

theorem row_sum (p : J → MvPolynomial σ K) (q : I → (σ →₀ ℕ)) (c : J → K) (i : I) :
    (∑ j, c j • (matrix p q).row j) i = coeff (q i) (∑ j, c j • p j) := by
  simp only [Finset.sum_apply,Pi.smul_apply,Matrix.row,matrix,
    Matrix.of_apply,coeff_sum,coeff_smul]

/-- Coefficient positions supplied by a predicate may range over an
infinite type. Only the monomials occurring in the rows need be inspected. -/
theorem separates_iff_minor [DecidableEq J] (p : J → MvPolynomial σ K)
    (D : (σ →₀ ℕ) → Prop) :
    Separates p D ↔ ∃ q : J → (σ →₀ ℕ), (∀ j, D (q j)) ∧ (matrix p q).det ≠ 0 := by
  classical
  constructor
  · intro h
    let S := (Finset.univ.biUnion fun j => (p j).support).filter D
    let q : S → (σ →₀ ℕ) := Subtype.val
    have hi : LinearIndependent K (matrix p q).row := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      apply h c
      intro d hd
      by_cases hs : d ∈ S
      · exact (row_sum p q c ⟨d,hs⟩).symm.trans (congrFun hc ⟨d,hs⟩)
      · have hz (j : J) : coeff d (p j) = 0 := by
          by_contra hne
          exact hs (Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,mem_support_iff.mpr hne⟩,hd⟩)
        simp [coeff_sum,coeff_smul,hz]
    obtain ⟨e,he⟩ := (independent_iff_minor _).mp hi
    exact ⟨q ∘ e,fun j => (Finset.mem_filter.mp (e j).2).2,he⟩
  · rintro ⟨q,hq,hdet⟩ c hc
    have hli : LinearIndependent K (matrix p q).row :=
      Matrix.linearIndependent_rows_of_det_ne_zero (A := matrix p q) hdet
    have hz : (∑ j, c j • (matrix p q).row j) = 0 := by
      funext j
      exact (row_sum p q c j).trans (hc (q j) (hq j))
    exact Fintype.linearIndependent_iff.mp hli c hz

theorem separates_univ (p : J → MvPolynomial σ K) :
    Separates p (fun _ => True) ↔ LinearIndependent K p := by
  constructor
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    exact h c (by intro d _; rw [hc,coeff_zero])
  · intro h c hc
    apply Fintype.linearIndependent_iff.mp h c
    ext d
    rw [hc d trivial,coeff_zero]

end Coefficients

section Symbolic

end Symbolic

section DegreeBound

variable {σ J K : Type*} [Field K] [Fintype J] [DecidableEq J]

theorem det_degree (M : Matrix J J (MvPolynomial σ K)) (i : σ)
    {d : ℕ} (hd : ∀ j k, degreeOf i (M j k) ≤ d) :
    degreeOf i M.det ≤ Fintype.card J * d := by
  classical
  rw [Matrix.det_apply']
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro e _
  apply (degreeOf_mul_le _ _ _).trans
  have hC (z : ℤ) : degreeOf i (z : MvPolynomial σ K) = 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial σ K),degreeOf_C]
  rw [hC,zero_add]
  apply (degreeOf_prod_le _ _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hd (e j) j)

end DegreeBound

end WeightedCube.OpenTest

end

/-!
# Clearing the pivot denominator in the second matrix

Every size-m minor of the coefficient matrix after homogenization equals
the original minor times (det C)^(B m), independently of the chosen
column list. In particular no valuation comparison can change.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.GuardDegree

open MvPolynomial

variable {σ τ J T K L : Type*} [Field K] [Field L] [Fintype J] [DecidableEq J]

/-- Cramer's formula for the inverse of a specialized pivot. -/
theorem clear_inverse (ψ : MvPolynomial σ K →+* L) (M : Matrix J J (MvPolynomial σ K))
    (h : ψ M.det ≠ 0) (j i : J) :
    ψ (M.adjugate j i) = ψ M.det * (ψ.mapMatrix M)⁻¹ j i := by
  let A := ψ.mapMatrix M
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (by rw [← ψ.map_det]; exact h)
  have he : A.adjugate = A.det • A⁻¹ := by
    calc
      A.adjugate = A.adjugate * (A * A⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = A.det • A⁻¹ := by
        rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  change ψ.mapMatrix M.adjugate j i = _
  rw [ψ.map_adjugate,ψ.map_det]
  exact congrArg (fun B : Matrix J J L => B j i) he

end WeightedCube.GuardDegree

end

/-!
# Degree bookkeeping for the two coefficient blocks

A row consists of a polynomial in the fresh noise, with coefficients
polynomial in the retained labels and finally in the point coordinates.
The first bound applies to either of the two outer blocks independently.
The second controls the degree of the final scalar probe.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Probe

open MvPolynomial GuardDegree

variable {K J E σ I : Type} [Field K] {m n c d : ℕ}

abbrev Triple (E σ I K : Type) [Field K] := MvPolynomial E (MvPolynomial σ (MvPolynomial I K))

structure Rect (n d : ℕ) (p : Triple E σ I K) : Prop where
  outer : totalDegree p ≤ n
  middle : ∀ a, totalDegree (coeff a p) ≤ n
  inner : ∀ a, Bounded d (coeff a p)

namespace Rect

variable {p q : Triple E σ I K}

theorem mono (hp : Rect m c p) (hm : m ≤ n) (hc : c ≤ d) : Rect n d p :=
  ⟨hp.outer.trans hm,fun a => (hp.middle a).trans hm,fun a => (hp.inner a).mono hc⟩

theorem zero : Rect n d (0 : Triple E σ I K) := by
  exact ⟨by simp,fun a => by simp,fun a b => by simp⟩

theorem outer_C {g : MvPolynomial σ (MvPolynomial I K)} (hn : totalDegree g ≤ n)
    (hd : Bounded d g) : Rect n d (C g : Triple E σ I K) := by
  classical
  constructor
  · simp
  · intro a
    rw [coeff_C]
    split <;> simp [hn]
  · intro a
    rw [coeff_C]
    split
    · exact hd
    · exact fun b => by simp

theorem both_C {a : MvPolynomial I K} (h : totalDegree a ≤ d) :
    Rect 0 d (C (C a) : Triple E σ I K) :=
  outer_C (totalDegree_C _).le (bounded_C h)

theorem one : Rect 0 0 (1 : Triple E σ I K) := by
  simpa only [map_one] using
    (both_C (E := E) (σ := σ) (I := I) (K := K) totalDegree_one.le)

theorem variable_bound (i : E) : Rect 1 0 (X i : Triple E σ I K) := by
  classical
  refine ⟨(totalDegree_X _).le,?_,?_⟩
  · intro a
    rw [coeff_X']
    split <;> simp
  · intro a
    rw [coeff_X']
    split
    · exact bounded_one
    · exact fun b => by simp

theorem add (hp : Rect n d p) (hq : Rect n d q) : Rect n d (p+q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le hp.outer hq.outer),?_,?_⟩
  · intro a
    rw [coeff_add]
    exact (totalDegree_add _ _).trans (max_le (hp.middle _) (hq.middle _))
  · intro a
    rw [coeff_add]
    exact (hp.inner a).add (hq.inner a)

theorem sum (s : Finset J) (f : J → Triple E σ I K)
    (hf : ∀ j, Rect n d (f j)) : Rect n d (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem mul (hp : Rect m c p) (hq : Rect n d q) : Rect (m+n) (c+d) (p*q) := by
  classical
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.outer hq.outer),?_,?_⟩
  · intro a
    rw [coeff_mul]
    exact totalDegree_finsetSum_le fun b _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (hp.middle _) (hq.middle _))
  · intro a
    rw [coeff_mul]
    exact bounded_sum _ _ (fun _ => (hp.inner _).mul (hq.inner _))

theorem pow (hp : Rect n d p) (a : ℕ) : Rect (a*n) (a*d) (p^a) := by
  induction a with
  | zero => rw [zero_mul,zero_mul,pow_zero]; exact one
  | succ a ih => rw [Nat.succ_mul,Nat.succ_mul,pow_succ]; exact ih.mul hp

theorem product (s : Finset J) (a : J → ℕ) (f : J → Triple E σ I K)
    (hf : ∀ j, Rect n d (f j)) :
    Rect ((∑ j ∈ s, a j) * n) ((∑ j ∈ s, a j) * d) (∏ j ∈ s, f j ^ a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,zero_mul,zero_mul,Finset.prod_empty]; exact one
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,add_mul,add_mul,Finset.prod_insert hj]
    exact ((hf j).pow (a j)).mul ih

end Rect

end WeightedCube.Probe

end

/-!
# Formal directional derivatives in every characteristic

A nonconstant multiaffine equation supplies a nonzero row of the
linearized system. In a slope step, ordinary first derivatives suffice
even when the characteristic divides the exponent of the step.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube

section Gradient

open MvPolynomial

variable {I A : Type*} [CommRing A]

/-- The Euler operator in one coordinate acts diagonally on monomials. -/
theorem euler_coeff (f : MvPolynomial I A) (i : I) (d : I →₀ ℕ) :
    coeff d (X i * pderiv i f) = d i • coeff d f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [X_mul_pderiv_monomial,coeff_smul,coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq =>
    rw [map_add,mul_add,coeff_add,coeff_add,hp,hq,smul_add]

/-- A single nonzero term of degree one in one slot is enough. -/
theorem gradient_nonzero {f : MvPolynomial I A} {i : I} {d : I →₀ ℕ}
    (hi : d i = 1) (hd : coeff d f ≠ 0) : pderiv i f ≠ 0 := by
  intro h
  have he := euler_coeff f i d
  rw [h,mul_zero,coeff_zero,hi,one_smul] at he
  exact hd he.symm

/-- A multiaffine polynomial with zero constant term has a nonzero
partial derivative as soon as it is nonzero. -/
theorem multiaffine_gradient {f : MvPolynomial I A}
    (h : f ≠ 0) (h0 : coeff 0 f = 0)
    (ha : ∀ d, coeff d f ≠ 0 → ∀ i, d i ≤ 1) :
    ∃ i, pderiv i f ≠ 0 := by
  classical
  have hcoeff : ∃ d, coeff d f ≠ 0 := by
    by_contra! hall
    apply h
    ext d
    rw [hall,coeff_zero]
  obtain ⟨d,hd⟩ := hcoeff
  have hd0 : d ≠ 0 := fun he => hd (he ▸ h0)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd0
  have he : d i = 1 := Nat.le_antisymm (ha _ hd i) (Nat.one_le_iff_ne_zero.mpr hi)
  exact ⟨i,gradient_nonzero he hd⟩

end Gradient

section Differential

end Differential

section FirstOrder

end FirstOrder

section LocalEquation

end LocalEquation

end WeightedCube

end

/-!
# From bounded test products to the noise-free dimension bound

The matrix is normalized over the ambient field. Integral representatives
of its normalized rows reduce to row polynomials. The noise variables
may be assigned arbitrary integral polynomials before reduction, since
any residual combination in the noise-free space is unaffected. This
enables the bounded-dimensional replacements modulo the noise scale.
A nonzero residue minor stays nonzero in the ambient field.
-/

noncomputable section
set_option autoImplicit false

namespace WeightedCube.Lift

open MvPolynomial Minor

section Ordinary

variable {σ J N A B : Type*} [CommRing A] [CommRing B]
    {S : Finset (σ →₀ ℕ)}

/-- Interpret the ordinary block of one row as a polynomial. -/
def ordinary (M : Matrix J (S ⊕ N) A) (j : J) : MvPolynomial σ A :=
  ∑ d : S, monomial d.val (M j (.inl d))

theorem coeff_ordinary (M : Matrix J (S ⊕ N) A) (j : J) (d : σ →₀ ℕ)
    [Decidable (d ∈ S)] :
    coeff d (ordinary M j) = if hd : d ∈ S then M j (.inl ⟨d,hd⟩) else 0 := by
  classical
  rw [ordinary,coeff_sum]
  by_cases hd : d ∈ S
  · rw [dif_pos hd,Fintype.sum_eq_single ⟨d,hd⟩]
    · rw [coeff_monomial,if_pos rfl]
    · intro a ha
      rw [coeff_monomial,if_neg (fun he => ha (Subtype.ext he))]
  · rw [dif_neg hd]
    apply Finset.sum_eq_zero
    intro a _
    rw [coeff_monomial,if_neg (fun he : a.val = d => hd (he ▸ a.property))]

theorem map_ordinary (φ : A →+* B) (M : Matrix J (S ⊕ N) A) (j : J) :
    MvPolynomial.map φ (ordinary M j) = ordinary (M.map φ) j := by
  classical
  ext d
  rw [coeff_map,coeff_ordinary,coeff_ordinary]
  split_ifs
  · rfl
  · exact map_zero _

theorem ordinary_mul [Fintype J] (C : Matrix J J A) (M : Matrix J (S ⊕ N) A) (j : J) :
    ordinary (C*M) j = ∑ k, C j k • ordinary M k := by
  classical
  ext d
  rw [coeff_ordinary,coeff_sum]
  by_cases hd : d ∈ S
  · simp only [hd,dif_pos,Matrix.mul_apply,coeff_smul,smul_eq_mul,coeff_ordinary]
  · simp [hd,coeff_smul,coeff_ordinary]

theorem ordinary_code {K : Type*} [Field K] {R : J → Row σ K N}
    (h : Covers S R) (j : J) :
    ordinary (codeMatrix S R) j = (R j).1 := by
  classical
  ext d
  rw [coeff_ordinary]
  split_ifs with hd
  · rfl
  · exact (h j d hd).symm

end Ordinary

section Noise

end Noise

section Lift

variable {σ J N L O K : Type*} [Field L] [CommRing O] [Field K]
    [Fintype J] [DecidableEq J]
    {S : Finset (σ →₀ ℕ)} {M : Matrix J (S ⊕ N) L}
    {R : J → Row σ K N} {ι : O →+* L} {π : O →+* K}

/-- A nonzero residue minor remains nonzero over the ambient field.
No comparison of valuations is needed in this step. -/
theorem independent_lift (hinj : Function.Injective ι) (p : J → MvPolynomial σ O)
    (h : LinearIndependent K (fun j => MvPolynomial.map π (p j))) :
    LinearIndependent L (fun j => MvPolynomial.map ι (p j)) := by
  classical
  rw [← OpenTest.separates_univ,OpenTest.separates_iff_minor] at h ⊢
  obtain ⟨q,hq,hdet⟩ := h
  let A : Matrix J J O := Matrix.of fun j i => coeff (q i) (p j)
  have hp : OpenTest.matrix (fun j => MvPolynomial.map π (p j)) q = π.mapMatrix A := by
    ext j i
    exact coeff_map _ _ _
  have hi : OpenTest.matrix (fun j => MvPolynomial.map ι (p j)) q = ι.mapMatrix A := by
    ext j i
    exact coeff_map _ _ _
  rw [hp,← π.map_det] at hdet
  refine ⟨q,hq,?_⟩
  rw [hi,← ι.map_det]
  intro hz
  have he : A.det = 0 := hinj (hz.trans (map_zero _).symm)
  exact hdet (by rw [he,map_zero])

/-- Residue dimension cannot exceed the dimension of a space of lifts. -/
theorem dimension_lift (hinj : Function.Injective ι)
    (V : Submodule L (MvPolynomial σ L)) [Module.Finite L V]
    (W : Submodule K (MvPolynomial σ K)) [Module.Finite K W]
    (hlift : ∀ w ∈ W, ∃ q : MvPolynomial σ O,
      MvPolynomial.map π q = w ∧ MvPolynomial.map ι q ∈ V) :
    Module.finrank K W ≤ Module.finrank L V := by
  classical
  let b := Module.finBasis K W
  choose q hq hk using fun j => hlift (b j).1 (b j).2
  have hi : LinearIndependent K (fun j => MvPolynomial.map π (q j)) := by
    simp_rw [hq]
    exact b.linearIndependent.map' W.subtype W.ker_subtype
  have hu := independent_lift hinj q hi
  let v := fun j => (⟨MvPolynomial.map ι (q j),hk j⟩ : V)
  have hv : LinearIndependent L v := LinearIndependent.of_comp V.subtype hu
  simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank

end Lift

end WeightedCube.Lift

end
