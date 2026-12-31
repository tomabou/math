import Rank2.Eliminate.Arithmetic

/-! One step of conditional Euclidean division. In the zero branch
the leading coefficient can be dropped. In the other branch it is safe
to invert it and cancel the leading term of the dividend. -/
set_option autoImplicit false
namespace Rank2.Synth.Eliminate.U
open Polynomial

def top (p : U) : Tm := p.atD (p.size-1)

def trim (p : U) : U := ⟨p.size-1, p.atD⟩

def cancel (p q : U) : U :=
  let c := q.top.mul p.top.inv
  let k := q.size-p.size
  capture ⟨q.size-1, fun i => (q.atD i).add
    (c.mul (if k ≤ i then p.atD (i-k) else .zero)).neg⟩

variable {K : Type} [Field K] {x : ℕ → K} {p q : U}

theorem null (hs : p.size = 0) : p.poly x = 0 := by
  ext i
  exact (gone (by omega : p.size ≤ i)).trans (coeff_zero _).symm

theorem nonzero (h : p.top.eval x ≠ 0) : p.poly x ≠ 0 := by
  intro he
  apply h
  rw [top,← coeff,he,coeff_zero]

theorem degree (h : p.top.eval x ≠ 0) :
    (p.poly x).natDegree = p.size-1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · have := short (nonzero h)
    omega
  · rw [coeff]
    exact h

theorem poly_trim (h : p.top.eval x = 0) : p.trim.poly x = p.poly x := by
  apply pack (fun i => (coeff p x i).symm)
  intro i hi
  by_cases he : i = p.size - 1
  · rw [he,coeff]
    exact h
  · exact gone (by omega)

theorem poly_cancel (h : p.top.eval x ≠ 0) (hle : p.size ≤ q.size) :
    (p.cancel q).poly x = q.poly x -
      C (q.top.eval x * (p.top.eval x)⁻¹) * (p.poly x * X^(q.size-p.size)) := by
  have hs : 0 < p.size := Nat.pos_of_ne_zero fun hz => nonzero h (null hz)
  simp only [cancel,poly_capture]
  apply pack
  · intro i
    rw [coeff_sub,coeff_C_mul,coeff_mul_X_pow',coeff,coeff]
    simp only [Tm.eval,sub_eq_add_neg]
    split <;> rfl
  · intro i hi
    rw [coeff_sub,coeff_C_mul,coeff_mul_X_pow',ite_eq_left (show q.size-p.size ≤ i by omega)]
    by_cases he : i = q.size-1
    · rw [he,show q.size-1-(q.size-p.size) = p.size-1 by omega,coeff,coeff]
      change q.top.eval x - q.top.eval x * (p.top.eval x)⁻¹ * p.top.eval x = 0
      rw [mul_assoc,inv_mul_cancel₀ h,mul_one,sub_self]
    · rw [gone (show q.size ≤ i by omega),gone (show p.size ≤ i-(q.size-p.size) by omega),
        mul_zero,sub_zero]

theorem congruent (h : p.top.eval x ≠ 0) (hle : p.size ≤ q.size) :
    p.poly x ∣ q.poly x - (p.cancel q).poly x := by
  rw [poly_cancel h hle,sub_sub_cancel]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

theorem on_root (h : p.top.eval x ≠ 0) (hle : p.size ≤ q.size) {z : K}
    (hz : (p.poly x).eval z = 0) :
    ((p.cancel q).poly x).eval z = (q.poly x).eval z := by
  rw [poly_cancel h hle,eval_sub,eval_mul,eval_mul,hz,zero_mul,mul_zero,sub_zero]

end Rank2.Synth.Eliminate.U
