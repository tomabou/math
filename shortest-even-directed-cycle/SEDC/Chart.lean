import SEDC.Normalized
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# A common parametrization of the marked minors

For a block of `t` coordinates the small matrix is `I + T diag(y)`.
The two factors from the outer matrix use the basis `1, yᵢ`.
The two adjugates use a common list consisting of the determinant of
the small matrix and the entries of its adjugate multiplied by `diag(y)`.
Collecting the four factors *before* counting parameters removes every
dependence on the order of the original matrix.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Chart

open MvPolynomial

abbrev IJ (t : ℕ) := Fin t × Fin t
abbrev Outer (t : ℕ) := Option (Fin t)
abbrev Inner (t : ℕ) := Option (IJ t)
abbrev Four (t : ℕ) := Outer t × Outer t × Inner t × Inner t
abbrev Param (t : ℕ) := Option (IJ t ⊕ Four t)
abbrev Rect (m n : ℕ) (k : Type) := Matrix (Fin m) (Fin n) k
abbrev Poly (t : ℕ) (k : Type) [CommRing k] := MvPolynomial (Fin t) k

variable {m n t : ℕ} {k L : Type} [CommRing k] [CommRing L]

/-- The coefficients of a linear combination may lie in a smaller ring. -/
def lin {ι : Type} [Fintype ι] (φ : k →+* L) (b : ι → L) (x : ι → k) :=
  ∑ i, φ (x i) * b i

theorem lin_sum {ι J : Type} [Fintype ι] [Fintype J] (φ : k →+* L)
    (b : ι → L) (x : J → ι → k) :
    lin φ b (∑ j, x j) = ∑ j, lin φ b (x j) := by
  simp only [lin, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

def tensor (u : Outer t → k) (v : Inner t → k) (q : Four t) :=
  u q.1 * u q.2.1 * (v q.2.2.1 * v q.2.2.2)

def weights (x y : Outer t → k) (r s p q : Inner t → k) (j : Four t) :=
  x j.1 * y j.2.1 *
    (r j.2.2.1 * s j.2.2.2 + p j.2.2.1 * q j.2.2.2)

theorem lin_tensor (φ : k →+* L) (u : Outer t → L) (v : Inner t → L)
    (x y : Outer t → k) (r s p q : Inner t → k) :
    lin φ (tensor u v) (weights x y r s p q) =
      lin φ u x * lin φ u y * (lin φ v r * lin φ v s + lin φ v p * lin φ v q) := by
  simp only [lin, Fintype.sum_prod_type, tensor, weights, map_mul, map_add]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1 <;>
    (rw [Finset.sum_mul_sum, Finset.sum_mul]
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [Finset.sum_mul]
     refine Finset.sum_congr rfl fun j _ => ?_
     rw [Finset.sum_mul_sum, Finset.mul_sum]
     refine Finset.sum_congr rfl fun a _ => ?_
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun b _ => ?_
     ring)

def collect (x : Fin n → Fin n → Outer t → k) (r : Fin n → Fin n → Inner t → k) :
    Four t → k :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
    if i < j ∧ b < a then weights (x i a) (x j b) (r a i) (r b j) (r a j) (r b i)
    else 0

theorem lin_collect (φ : k →+* L) (u : Outer t → L) (v : Inner t → L)
    (x : Fin n → Fin n → Outer t → k) (r : Fin n → Fin n → Inner t → k) :
    lin φ (tensor u v) (collect x r) =
      mark (Matrix.of fun i j => lin φ u (x i j)) (Matrix.of fun i j => lin φ v (r i j)) := by
  simp only [collect, lin_sum, mark, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · exact lin_tensor ..
  · simp [lin]

/-- The variables of the block occur in the diagonal only. -/
def diag (t : ℕ) (k : Type) [CommRing k] : Rect t t (Poly t k) :=
  Matrix.diagonal X

def core (T : Rect t t k) : Rect t t (Poly t k) :=
  1 + T.map C * diag t k

def outer (t : ℕ) (k : Type) [CommRing k] : Outer t → Poly t k
  | none => 1
  | some i => X i

def inner (T : Rect t t k) : Inner t → Poly t k
  | none => (core T).det
  | some (i,j) => X i * (core T).adjugate i j

def small (z : Param t → k) : Rect t t k :=
  Matrix.of fun i j => z (some (.inl (i,j)))

def decode (z : Param t → k) : Poly t k :=
  C (z none) * lin C (tensor (outer t k) (inner (small z))) (fun q => z (some (.inr q)))

theorem core_entry (T : Rect t t k) (i j : Fin t) :
    core T i j = (if i = j then 1 else 0) + C (T i j) * X j := by
  simp only [core, diag, Matrix.add_apply, Matrix.one_apply, Matrix.mul_diagonal, Matrix.map_apply]

theorem map_core (φ : k →+* L) (T : Rect t t k) :
    (map φ).mapMatrix (core T) = core (T.map φ) := by
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, core_entry,
    map_add, map_mul, map_C, map_X, apply_ite (map φ), map_one, map_zero]

theorem map_inner (φ : k →+* L) (T : Rect t t k) (j : Inner t) :
    map φ (inner T j) = inner (T.map φ) j := by
  match j with
  | none => rw [inner, inner, RingHom.map_det, map_core]
  | some (a,b) =>
    have h := (map φ).map_adjugate (core T)
    rw [map_core] at h
    rw [inner, inner, map_mul, map_X, ← h]
    rfl

theorem map_outer (φ : k →+* L) (i : Outer t) :
    map φ (outer t k i) = outer t L i := by
  cases i <;> simp [outer]

theorem map_decode (φ : k →+* L) (z : Param t → k) :
    map φ (decode z) = decode (φ ∘ z) := by
  have h : small (φ ∘ z) = (small z).map φ := rfl
  simp only [decode, h, lin, map_mul, map_C, map_sum, tensor,
    map_inner, map_outer, Function.comp_apply]

/-- Coefficients of the common model, interpreted over any base ring. -/
def model (t : ℕ) (k : Type) [CommRing k] (m : Fin t →₀ ℕ) :
    MvPolynomial (Param t) k :=
  coeff m (decode (X : Param t → MvPolynomial (Param t) k))

theorem model_at (φ : k →+* L) (z : Param t → L) (m : Fin t →₀ ℕ) :
    eval₂Hom φ z (model t k m) = coeff m (decode z) := by
  have h : eval₂Hom φ z ∘ (X : Param t → MvPolynomial (Param t) k) = z := by
    funext j
    simp
  rw [model, ← MvPolynomial.coeff_map, map_decode, h]

theorem model_map (φ : k →+* L) (m : Fin t →₀ ℕ) :
    map φ (model t k m) = model t L m := by
  have h : map φ ∘ (X : Param t → MvPolynomial (Param t) k) = X := by
    funext j
    simp
  rw [model, model, ← MvPolynomial.coeff_map, map_decode, h]

/-- A division-free adjugate version of the matrix inversion lemma. -/
theorem adj_update [IsDomain k] (A : Rect n t k) (B : Rect t n k)
    (h : (1 + B * A).det ≠ 0) :
    (1 + A * B).adjugate = (1 + B * A).det • (1 : Rect n n k) -
      A * (1 + B * A).adjugate * B := by
  have hd : (1 + A * B).det ≠ 0 := by rw [Matrix.det_one_add_mul_comm]; exact h
  have hr : IsLeftRegular (1 + A * B).det := fun _ _ he => mul_left_cancel₀ hd he
  have hc : (1 + A * B) * A = A * (1 + B * A) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  refine (Matrix.isRegular_of_isLeftRegular_det hr).left ?_
  simp only
  rw [Matrix.mul_adjugate, Matrix.det_one_add_mul_comm, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc,
    Matrix.mul_assoc A, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, smul_add, add_sub_cancel_right]

theorem core_nz [Nontrivial k] (T : Rect t t k) : (core T).det ≠ 0 := by
  have he : (eval (0 : Fin t → k)).mapMatrix (core T) = 1 := by
    refine Matrix.ext fun i j => ?_
    simp [core_entry, Matrix.one_apply]
  intro h
  have hz := congrArg (eval (0 : Fin t → k)) h
  rw [RingHom.map_det, he, Matrix.det_one, map_zero] at hz
  exact one_ne_zero hz

def coeffs (R : Rect n n k) (W : Rect n t k) (V : Rect t n k)
    (a i : Fin n) : Inner t → k
  | none => R a i
  | some (p,q) => -(W a p * (V * R) q i)

theorem adj_entries [IsDomain k] (R : Rect n n k) (W : Rect n t k) (V : Rect t n k) :
    Matrix.of (fun a i => lin C (inner (V * W)) (coeffs R W V a i)) =
      ((1 : Rect n n (Poly t k)) + W.map C * diag t k * V.map C).adjugate * R.map C := by
  have h : V.map (C : k →+* Poly t k) * (W.map C * diag t k) = (V * W).map C * diag t k := by
    rw [← Matrix.mul_assoc, Matrix.map_mul]
  rw [adj_update _ _ (by rw [h]; exact core_nz (V * W)), h]
  change _ = ((core (V * W)).det • (1 : Rect n n (Poly t k)) -
    W.map C * diag t k * (core (V * W)).adjugate * V.map C) * R.map C
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc _ (V.map C),
    ← Matrix.map_mul, Matrix.mul_assoc (W.map C * _), Matrix.mul_assoc (W.map C)]
  refine Matrix.ext fun a i => ?_
  rw [Matrix.of_apply, lin, Fintype.sum_option, Fintype.sum_prod_type, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.mul_apply]
  simp only [coeffs, inner, map_neg, map_mul, neg_mul, Finset.sum_neg_distrib]
  rw [mul_comm (C (R a i)), ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.map_apply, diag, Matrix.diagonal_mul, Matrix.mul_apply,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.map_apply]
  ring

def pack (c : k) (T : Rect t t k) (P : Four t → k) : Param t → k
  | none => c
  | some (.inl (i,j)) => T i j
  | some (.inr q) => P q

theorem decode_pack [IsDomain k] (c : k) (x : Fin n → Fin n → Outer t → k)
    (R : Rect n n k) (W : Rect n t k) (V : Rect t n k) :
    decode (pack c (V * W) (collect x (coeffs R W V))) =
      C c * mark (Matrix.of fun i j => lin C (outer t k) (x i j))
        (((1 : Rect n n (Poly t k)) + W.map C * diag t k * V.map C).adjugate * R.map C) := by
  have h : small (pack c (V * W) (collect x (coeffs R W V))) = V * W := by
    refine Matrix.ext fun i j => ?_
    rfl
  rw [decode, h, ← adj_entries, ← lin_collect]
  rfl

end SEDC.Chart

end
