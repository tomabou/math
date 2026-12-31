import Rank2.Internal.Series
import Rank2.Internal.Ports

/-! Extract the four mixed conditions without differentiating in positive
characteristic: use the direction eᵢ + X eⱼ over the polynomial ring. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

open Polynomial
variable {K : Type} [Field K] {m : ℕ} {a : Left m K} {B : Mid m K} {b : Right m K}
    {s : Support m} {t : Fin m → K}

theorem Vanishes.single (h : Vanishes a B b s t) {i : Fin m} (hi : s i = true) :
    Single a B b i := by
  have hc (n : ℕ) : a * pin (K := K) i * (B * pin (K := K) i)^n * b = 0 := by
    rw [pin_eq]
    have hy (j : Fin m) (hj : s j = false) : (if j = i then (1:K) else 0) = 0 := by
      simp [show j ≠ i from fun he => by subst j; simp [hi] at hj]
    exact h.moment (RingHom.id K) _ hy n
  constructor
  · simpa only [pow_zero, Matrix.mul_one, pin_direct, Matrix.zero_apply]
      using congrArg (fun M => M () ()) (hc 0)
  · simpa only [pow_one, ← Matrix.mul_assoc, pin_hit, Matrix.zero_apply]
      using congrArg (fun M => M () ()) (hc 1)

theorem Vanishes.doPair (h : Vanishes a B b s t) {i j : Fin m} (hi : s i = true)
    (hj : s j = true) (n : ℕ) :
    let D := (pin (K := K) i).map C + (X : K[X]) • (pin (K := K) j).map C
    (a.map C * D * (B.map C * D)^n * b.map C) () () = 0 := by
  let y : Fin m → K[X] := fun p =>
    (if p = i then 1 else 0) + X * (if p = j then 1 else 0)
  have he : scale y = (pin (K := K) i).map C + (X : K[X]) • (pin (K := K) j).map C := by
    rw [pin_eq, pin_eq, ← scale_field, ← scale_field, scale_map, scale_map]
    ext p q
    by_cases hp : p = q
    · subst p
      by_cases hqi : q.1 = i <;> by_cases hqj : q.1 = j <;> simp [scale,y,hqi,hqj]
    · simp [scale,hp]
  have hy : ∀ p, s p = false → y p = 0 := by
    intro p hp
    have hpi : p ≠ i := fun e => by subst p; simp [hi] at hp
    have hpj : p ≠ j := fun e => by subst p; simp [hj] at hp
    simp [y,hpi,hpj]
  have hm := h.moment C y hy n
  rw [he] at hm
  exact congrArg (fun M => M () ()) hm

theorem Vanishes.mixed (h : Vanishes a B b s t) {i j : Fin m} (hi : s i = true)
    (hj : s j = true) : Internal.mixed a B b i j = 0 := by
  have e := congrArg (fun p => Polynomial.coeff p 1) (h.doPair hi hj 1)
  simp only [pow_one, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, pin_hit, coeff_add, coeff_X_mul, coeff_C] at e
  simpa [Internal.mixed,add_comm] using e

theorem Vanishes.cubic (h : Vanishes a B b s t) {i j : Fin m} (hi : s i = true)
    (hj : s j = true) : Internal.cubic a B b i j = 0 := by
  have e := congrArg (fun p => Polynomial.coeff p 1) (h.doPair hi hj 2)
  simp only [pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, pin_triple, coeff_add, coeff_X_mul, coeff_C] at e
  simpa [Internal.cubic, add_comm, add_left_comm, add_assoc] using e

set_option maxHeartbeats 1200000 in
theorem Vanishes.quartic (h : Vanishes a B b s t) {i j : Fin m} (hi : s i = true)
    (hj : s j = true) : Internal.quartic a B b i j = 0 := by
  have e := congrArg (fun p => Polynomial.coeff p 2) (h.doPair hi hj 3)
  simp only [pow_succ, pow_zero, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.map_mul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, pin_quadruple,
    coeff_add, coeff_X_mul, coeff_C] at e
  simpa [Internal.quartic, add_comm, add_left_comm, add_assoc] using e

theorem Vanishes.local_conditions (h : Vanishes a B b s t) : Local a B b s :=
  ⟨fun _ hi => h.single hi, fun _ _ _ hi hj =>
    ⟨h.mixed hi hj,h.cubic hi hj,h.cubic hj hi,h.quartic hi hj⟩⟩

end Rank2.Internal
