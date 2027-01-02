import SEDC.Restriction
import SEDC.Jacobi
import WeightedEdmonds.Local.Parametrization
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A representation at every nonsingular center

Multiplication by the extra determinant lets the two marked entries
be expressed through two ordinary adjugate entries. No division by the
determinant of a polynomial matrix is needed.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Chart

open MvPolynomial WSlope.Global WSlope.Param

variable {n t : ℕ}

section Ring

variable {k : Type} [CommRing k]

theorem det_mul_H [CharP k 2] (B M : Rect n n k) :
    M.det * H B M = mark B M.adjugate := by
  simp only [H, mark, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · rw [mul_left_comm, det_mul_det₂]
  · exact mul_zero _

theorem mark_smul (B Q : Rect n n k) (c : k) :
    mark B (c • Q) = c^2 * mark B Q := by
  simp only [mark, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · exact (mul_zero _).symm

theorem adj_factor (M R D : Rect n n k) (h : M * R = 1) :
    (M + D).adjugate = M.det • ((1 + R * D).adjugate * R) := by
  have hA : M.adjugate = M.det • R := by
    calc
      _ = M.adjugate * (M * R) := by rw [h, Matrix.mul_one]
      _ = M.det • R := by
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hB : M + D = M * (1 + R * D) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul]
  rw [hB, Matrix.adjugate_mul_distrib, hA, Matrix.mul_smul]

/-- Arbitrary diagonal scaling of the labels, with an overall scalar. -/
def scaled (c : k) (w : Labels n → k) : Poly (n*n+n*n) k :=
  C c * eval₂Hom C (fun i => C (w i) * X i) (F n k)

theorem scaled_map {L : Type} [CommRing L] (φ : k →+* L) (c : k) (w : Labels n → k) :
    map φ (scaled c w) = scaled (φ c) (φ ∘ w) := by
  have h : (map φ).comp (eval₂Hom C (fun i => C (w i) * X i)) =
      (eval₂Hom C (fun i => C (φ (w i)) * X i)).comp (map φ) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  have hF := DFunLike.congr_fun h (F n k)
  rw [RingHom.comp_apply, RingHom.comp_apply, map_F] at hF
  rw [scaled, scaled, map_mul, map_C, hF]
  rfl

theorem eval_scaled (c : k) (w θ : Labels n → k) :
    eval θ (scaled c w) = c * ((Xmat n (w*θ) + Ymat n (w*θ)).det *
      H (Xmat n (w*θ)) (Xmat n (w*θ) + Ymat n (w*θ))) := by
  rw [scaled, map_mul, eval_C, ← RingHom.comp_apply]
  exact congrArg (c * ·) (hom_F _ (w * θ) (by intro i; simp))

end Ring

section Field

variable {k : Type} [Field k] (e : Block t (Labels n))

theorem restrict_scaled (c : k) (w θ : Labels n → k) :
    atBlock e θ (scaled c w) =
      C c * ((Xmat n (w*θ) + Ymat n (w*θ)).map C +
        (Xmat n (delta e w) + Ymat n (delta e w))).det *
        H ((Xmat n (w*θ)).map C + Xmat n (delta e w))
          ((Xmat n (w*θ) + Ymat n (w*θ)).map C +
            (Xmat n (delta e w) + Ymat n (delta e w))) := by
  let v := (C ∘ (w*θ) : Labels n → Poly t k) + delta e w
  have h (i : Labels n) :
      ((atBlock e θ).comp (eval₂Hom C (fun j => C (w j) * X j))) (X i) = v i := by
    simp only [v, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
      RingHom.comp_apply, eval₂Hom_X', map_mul, atBlock_C, atBlock_X, delta]
    ring
  have hx : Xmat n v = (Xmat n (w*θ)).map C + Xmat n (delta e w) := rfl
  have hy : Xmat n v + Ymat n v = (Xmat n (w*θ) + Ymat n (w*θ)).map C +
      (Xmat n (delta e w) + Ymat n (delta e w)) := by
    refine Matrix.ext fun i j => ?_
    simp only [v, Xmat_apply, Ymat_apply, Pi.add_apply, Function.comp_apply,
      Matrix.add_apply, Matrix.map_apply, map_add]
    ring
  rw [scaled, map_mul, atBlock_C, ← RingHom.comp_apply, hom_F _ v h, hy, hx, mul_assoc]

variable [CharP k 2]

theorem represent (c : k) (w θ : Labels n → k)
    (hm : (Xmat n (w*θ) + Ymat n (w*θ)).det ≠ 0) :
    atBlock e θ (scaled c w) = decode
      (params e w (c * (Xmat n (w*θ) + Ymat n (w*θ)).det^2)
        (Xmat n (w*θ)) (Xmat n (w*θ) + Ymat n (w*θ))⁻¹) := by
  let M := Xmat n (w*θ) + Ymat n (w*θ)
  have h : M.map (C : k →+* Poly t k) * (M⁻¹).map C = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm)]
    exact map_one (C : k →+* Poly t k).mapMatrix
  have hd : (M.map (C : k →+* Poly t k)).det = C M.det := (RingHom.map_det C M).symm
  rw [restrict_scaled, mul_assoc, det_mul_H, adj_factor _ _ _ h, mark_smul, hd,
    decode_params, map_mul, map_pow, mul_assoc]

theorem represent_at (c : k) (w θ : Labels n → k) (h : eval θ (scaled c w) ≠ 0) :
    ∃ z : Param t → k, atBlock e θ (scaled c w) = decode z := by
  rw [eval_scaled] at h
  exact ⟨_,represent e c w θ (left_ne_zero_of_mul (right_ne_zero_of_mul h))⟩

omit [CharP k 2] in
theorem represent_normalized (B R : Rect n n k) :
    atBlock e 0 (normF B R) = decode (params e 1 1 B R) := by
  have he (i : Labels n) : atBlock e (0 : Labels n → k) (X i) =
      delta e (1 : Labels n → k) i := by simp [delta]
  rw [hom_normF _ C _ (atBlock_C e 0) he, decode_params, map_one, one_mul]

end Field

end SEDC.Chart

end
