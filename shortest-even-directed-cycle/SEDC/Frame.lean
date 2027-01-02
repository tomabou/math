import SEDC.Translated
import SEDC.ChartDegree
import WeightedEdmonds.Local.Relations

/-!
# A bounded-degree guard for the initial frame

The frame consists of an outer matrix and an independent matrix of
inverse coordinates. The polynomial guard is evaluated on every frame,
including singular ones. Invertibility is imposed separately.
-/

noncomputable section
set_option autoImplicit false

namespace SEDC.Frame

open MvPolynomial WSlope WSlope.Global WSlope.Param
open WScaling.Interface

variable {n s : ℕ} {k ι : Type} [Field k]

def start (c : Labels n → k) : Full 1 4 (Labels n) k :=
  coefficients 4 c (current (F n k) (fun _ => 0) 0 1)

def frameSlice (e : Block s (Labels n)) (u : Labels n → k) : Slice 1 (Local s 4) k :=
  centerPart e (observe s (coefficients 4 0
    (current (normF (Xmat n u) (Ymat n u)) (fun _ => 0) 0 1)))

private theorem normalized (e : Block s (Labels n)) (u : Labels n → k)
    (b : Fin 1) (i : Local s 4) :
    frameSlice e u b i =
      coeff (box (Fin s) 4 i) (atBlock e 0 (normF (Xmat n u) (Ymat n u))) := by
  change coeff (box (Labels n) 4 (insertLocal e i)) (WeightedCube.shift 0
    (current _ (fun _ => 0) 0 1 b)) = _
  rw [current_zero, if_pos (show b.val = 0 by omega), atBlock_coeff]

theorem slice [CharP k 2] (e : Block s (Labels n)) (c u : Labels n → k)
    (hB : Xmat n c = Xmat n u)
    (hR : (Xmat n c + Ymat n c) * Ymat n u = 1) :
    centerPart e (observe s (start c)) =
      dilateSlice ((Xmat n c + Ymat n c).det ^ 2) (frameSlice e u) := by
  let M := Xmat n c + Ymat n c
  have hm : M.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hR
  have hr : M⁻¹ = Ymat n u := by
    calc
      _ = M⁻¹ * (M * Ymat n u) := by rw [show M * Ymat n u = 1 from hR, Matrix.mul_one]
      _ = _ := Matrix.nonsing_inv_mul_cancel_left M _ (isUnit_iff_ne_zero.mpr hm)
  have hf : Chart.scaled 1 (1 : Labels n → k) = F n k := by
    have he : eval₂Hom C (fun i : Labels n => C ((1 : Labels n → k) i) * X i) =
        RingHom.id (MvPolynomial (Labels n) k) := by
      apply MvPolynomial.ringHom_ext <;> intro j <;> simp
    rw [Chart.scaled, he, map_one, one_mul]
    rfl
  have hd := Chart.represent e (1 : k) 1 c (by rw [one_mul]; exact hm)
  rw [hf, one_mul, one_mul, hr, Chart.decode_params] at hd
  funext b i
  change coeff (box (Labels n) 4 (insertLocal e i)) (WeightedCube.shift c
    (current _ (fun _ => 0) 0 1 b)) = _
  rw [current_zero, if_pos (show b.val = 0 by omega), ← atBlock_coeff, hd,
    coeff_C_mul, dilateSlice, normalized, Chart.represent_normalized, Chart.decode_params,
    map_one, one_mul, hB]

/-- The variables of the guard are the entries of the two matrices
forming the frame, independent of the local displacement variables. -/
def symbolic (e : Block s (Labels n)) (k : Type) [Field k] :
    Slice 1 (Local s 4) (MvPolynomial (Labels n) k) :=
  fun _ i => coeff (box (Fin s) 4 i) (Chart.decode (Chart.params e 1 1
    (Xmat n (X : Labels n → MvPolynomial (Labels n) k)) (Ymat n X)))

theorem symbolic_degree (e : Block s (Labels n)) (b : Fin 1) (i : Local s 4) :
    (symbolic e k b i).totalDegree ≤ 6*(2+2*s) := by
  apply Chart.decode_degree
  exact Chart.params_degree _ _ _ (fun i j => by simp) (fun i j => by simp)

theorem symbolic_at (e : Block s (Labels n)) (u : Labels n → k) :
    mapSlice (eval u) (symbolic e k) = frameSlice e u := by
  have hx : (Xmat n X).map (eval u) = Xmat n u := by
    refine Matrix.ext fun i j => ?_
    simp
  have hy : (Ymat n X).map (eval u) = Ymat n u := by
    refine Matrix.ext fun i j => ?_
    simp
  funext b i
  rw [normalized, Chart.represent_normalized]
  change eval u (coeff _ (Chart.decode _)) = _
  rw [← MvPolynomial.coeff_map, Chart.map_decode, Chart.map_params, hx, hy]

theorem frame_guard [Fintype ι] (e : Block s (Labels n))
    (sys : System s 4 ι k) (ord : ι → ℕ) (u : Labels n → k)
    (h : Regular sys ord (frameSlice e u)) :
    GuardAt u (fun v => Regular sys ord (frameSlice e v)) (guardCost (6*(2+2*s)) sys) := by
  rw [← symbolic_at] at h
  have hg := regular_guard (symbolic e k) (symbolic_degree e) sys ord h
  exact hg.mono fun v hv => by rwa [← symbolic_at]

end SEDC.Frame

end
