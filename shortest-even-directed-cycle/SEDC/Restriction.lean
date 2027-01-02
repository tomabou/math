import SEDC.Chart
import WeightedEdmonds.Local.Certificates

/-!
# Restricting a block of coordinates

A label in either block changes one entry of the inner matrix. The proof
keeps the scale attached to the label. Thus the same construction covers
an unweighted initial frame and an arbitrary weighted stage.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC

abbrev Labels (n : ℕ) := Fin (n*n+n*n)

namespace Chart

open MvPolynomial WSlope.Global

variable {n t : ℕ} {k : Type} [CommRing k]

def position (a : Labels n) : Fin n × Fin n :=
  Fin.addCases finProdFinEquiv.symm finProdFinEquiv.symm a

@[simp] theorem position_x (i j : Fin n) : position (xIdx i j) = (i,j) := by
  simp [position, xIdx]

@[simp] theorem position_y (i j : Fin n) : position (yIdx i j) = (i,j) := by
  simp only [position, yIdx, Fin.addCases_right, Equiv.symm_apply_apply]

variable (e : Block t (Labels n)) (w : Labels n → k)

def left : Rect n t k :=
  Matrix.of fun i p => if (position (e p)).1 = i then w (e p) else 0

def right (e : Block t (Labels n)) (k : Type) [CommRing k] : Rect t n k :=
  Matrix.of fun p j => if (position (e p)).2 = j then 1 else 0

def linearPart (B : Rect n n k) (i j : Fin n) : Outer t → k
  | none => B i j
  | some p => if e p = xIdx i j then w (e p) else 0

def delta (a : Labels n) : Poly t k := C (w a) * extendBlock e X a

theorem delta_sum (a : Labels n) :
    delta e w a = ∑ p : Fin t, if e p = a then C (w (e p)) * X p else 0 := by
  by_cases h : a ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    simp [delta]
  · rw [delta, extendBlock_zero _ _ h, mul_zero]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun he => h ⟨i,he⟩).symm

theorem outer_matrix (B : Rect n n k) :
    Matrix.of (fun i j => lin C (outer t k) (linearPart e w B i j)) =
      B.map C + Xmat n (delta e w) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.of_apply, lin, Fintype.sum_option, Matrix.add_apply,
    Matrix.map_apply, Xmat_apply, delta_sum]
  simp only [outer, linearPart, mul_one]
  apply congrArg ((C (B i j) : Poly t k) + ·)
  refine Finset.sum_congr rfl fun p _ => ?_
  split <;> simp

theorem inner_term (i j : Fin n) (p : Fin t) :
    ((left e w).map (C : k →+* Poly t k) * diag t k) i p *
        ((right e k).map (C : k →+* Poly t k)) p j =
      (if e p = xIdx i j then C (w (e p)) * X p else 0) +
      (if e p = yIdx i j then C (w (e p)) * X p else 0) := by
  simp only [diag, Matrix.mul_diagonal, Matrix.map_apply, left, right, Matrix.of_apply]
  rcases idx_cases (e p) with ⟨r,c,he⟩ | ⟨r,c,he⟩ <;>
    by_cases hr : r = i <;> by_cases hc : c = j <;> simp [he,hr,hc]

theorem inner_matrix :
    (left e w).map C * diag t k * (right e k).map C =
      Xmat n (delta e w) + Ymat n (delta e w) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.add_apply, Xmat_apply, Ymat_apply,
      delta_sum, delta_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => inner_term e w i j p

/-- All sums over the original matrix indices are confined to these
scalars. The decoding polynomials are independent of those indices. -/
def params (c : k) (B R : Rect n n k) : Param t → k :=
  pack c (right e k * (R * left e w))
    (collect (linearPart e w B) (coeffs R (R * left e w) (right e k)))

theorem decode_params [IsDomain k] (c : k) (B R : Rect n n k) :
    decode (params e w c B R) =
      C c * mark (B.map C + Xmat n (delta e w))
        ((1 + R.map C * (Xmat n (delta e w) + Ymat n (delta e w))).adjugate * R.map C) := by
  rw [params, decode_pack, outer_matrix, ← inner_matrix, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

end Chart

end SEDC

end
