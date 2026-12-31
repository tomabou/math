import Rank2.Fast.Vector
import Mathlib.LinearAlgebra.Vandermonde

/-! The interpolation identity for polynomial multiplication, valid
over every field with 2k distinct elements. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Matrix
abbrev GridMat (k : ℕ) (K : Type) := Matrix (Fin (2*k)) (Fin (2*k)) K

variable {z : Fin (2*k) → K} {W : GridMat k K}

theorem delta (hw : W * vandermonde z = 1)
    (h : Fin (2*k)) (i j : Fin k) :
    ∑ l, W h l * (z l^i.val * z l^j.val) =
      if h.val = i.val+j.val then 1 else 0 := by
  let t : Fin (2*k) := ⟨i.val+j.val,by omega⟩
  simpa only [mul_apply,vandermonde_apply,t,pow_add,one_apply,← Fin.val_inj] using
    congrArg (fun M : GridMat k K => M h t) hw

theorem interp (hw : W * vandermonde z = 1)
    (A B : Fin k → K[X]) (h : Fin (2*k)) :
    ∑ l, C (W h l) * ((∑ i, C (z l ^ i.val) * A i) * (∑ j, C (z l ^ j.val) * B j)) =
      ∑ i, ∑ j, if h.val = i.val+j.val then A i * B j else 0 := by
  calc
    _ = ∑ l, ∑ i, ∑ j, C (W h l * (z l^i.val*z l^j.val)) * (A i * B j) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [map_mul]; ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul,← map_sum,delta hw]
      split <;> simp

def imageProd (a b : Fin (k*n) → K) (x : K) :=
  poly (blend a x) * poly (blend b x)

theorem reassemble (hw : W * vandermonde z = 1) (a b : Fin (k*n) → K) :
    (∑ h, (∑ l, C (W h l) * imageProd a b (z l)) * X^(n*h.val)) = poly a * poly b := by
  simp only [imageProd,poly_blend,interp hw]
  rw [blocks a,blocks b,Finset.sum_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let t : Fin (2*k) := ⟨i.val+j.val,by omega⟩
  rw [Finset.sum_eq_single t]
  · simp only [t,↓reduceIte,Nat.mul_add,pow_add]
    ring
  · intro h _ ne
    have hh : h.val ≠ i.val+j.val := fun e => ne (Fin.ext e)
    simp [hh]
  · simp

def pick (a : Fin (2*n) → K) (off j : ℕ) :=
  if off ≤ j then peek a (j-off) else 0

def conv (a b : Fin n → K) := vec (2*n) (poly a * poly b)

theorem short_prod (a b : Fin n → K) : Short (2*n) (poly a * poly b) := by
  rw [two_mul]
  exact (poly_short a).mul (poly_short b)

theorem pick_conv (a b : Fin n → K) (off j : ℕ) :
    pick (conv a b) off j = (poly a * poly b * X^off).coeff j := by
  rw [pick,conv,coeff_mul_X_pow',(short_prod a b).read]

theorem conv_step (hw : W * vandermonde z = 1) (a b : Fin (k*n) → K)
    (j : Fin (2*(k*n))) :
    conv a b j = ∑ h, ∑ l, W h l *
      pick (conv (blend a (z l)) (blend b (z l))) (n*h.val) j.val := by
  rw [conv,vec,← reassemble hw]
  simp only [Finset.sum_mul,finsetSum_coeff,pick_conv,imageProd,mul_assoc,coeff_C_mul]

end Rank2.Fast
