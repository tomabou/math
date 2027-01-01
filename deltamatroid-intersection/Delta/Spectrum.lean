module

public import Delta.Fast

/-! Simultaneous evaluation at all roots. V and K are used only to prove
the interpretation of matrices stored over F. No operation on K or V is
part of the simulated machine. -/
@[expose] public section

namespace Delta
open Matrix Finset
noncomputable section

structure Chart (F K : Type*) [Field F] [Field K] (l : ℕ) where
  f : F →+* K
  V : Sq K l
  ok : IsUnit V.det

variable {F K : Type*} [Field F] [Field K] {l : ℕ} {v : Chart F K l}

namespace Chart
variable (v)

def read : Sq F l →+* Sq K l where
  toFun A := v.V * v.f.mapMatrix A * v.V⁻¹
  map_zero' := by simp
  map_one' := by rw [map_one,Matrix.mul_one,Matrix.mul_nonsing_inv _ v.ok]
  map_add' _ _ := by rw [map_add, Matrix.mul_add,Matrix.add_mul]
  map_mul' A B := by
    rw [map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc v.V⁻¹ v.V, Matrix.nonsing_inv_mul _ v.ok, Matrix.one_mul]

theorem read_injective : Function.Injective v.read := by
  have he (A : Sq F l) : v.V⁻¹ * v.read A * v.V = v.f.mapMatrix A := by
    change v.V⁻¹ * (v.V * v.f.mapMatrix A * v.V⁻¹) * v.V = _
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ v.ok,Matrix.mul_one,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ v.ok,Matrix.one_mul]
  intro A B h
  exact Matrix.map_injective v.f.injective
    ((he A).symm.trans ((congrArg (fun M => v.V⁻¹ * M * v.V) h).trans (he B)))

def Enc (A : Sq F l) (x : Fin l → K) := v.read A = diagonal x

theorem enc_of (A : Sq F l) (x : Fin l → K) (h : v.V * v.f.mapMatrix A = diagonal x * v.V) :
    v.Enc A x := by
  change v.V * v.f.mapMatrix A * v.V⁻¹ = _
  rw [h,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ v.ok,Matrix.mul_one]

theorem constant (a : F) : v.Enc (diagonal fun _ => a) (fun _ => v.f a) := by
  apply v.enc_of
  have eq : v.f.mapMatrix (diagonal fun _ : Fin l => a) = diagonal (fun _ => v.f a) := by
    ext i j
    by_cases hi : i = j <;> simp [RingHom.mapMatrix_apply,hi]
  rw [eq]
  ext i j
  rw [mul_diagonal,diagonal_mul,mul_comm]

theorem zero : v.Enc 0 (fun _ => 0) := by simp [Enc]
theorem one : v.Enc 1 (fun _ => 1) := by simp [Enc]

namespace Enc
variable {v} {x y : Fin l → K} {A B L : Sq F l}

theorem eq_zero (h : v.Enc A x) : A = 0 ↔ ∀ i, x i = 0 := by
  rw [← v.read_injective.eq_iff,h,map_zero,diagonal_eq_zero]
  exact funext_iff

theorem add (h : v.Enc A x) (g : v.Enc B y) : v.Enc (A+B) (fun i => x i+y i) := by
  rw [Enc,map_add,h,g,diagonal_add]

theorem sub (h : v.Enc A x) (g : v.Enc B y) : v.Enc (A-B) (fun i => x i-y i) := by
  rw [Enc,map_sub,h,g,diagonal_sub]

theorem mul (h : v.Enc A x) (g : v.Enc B y) : v.Enc (A*B) (fun i => x i*y i) := by
  rw [Enc,map_mul,h,g,diagonal_mul_diagonal]

theorem pow (h : v.Enc A x) (n : ℕ) : v.Enc (A^n) (fun i => (x i)^n) := by
  rw [Enc,map_pow,h,diagonal_pow]; rfl

theorem sum {I : Type*} [Fintype I] {A : I → Sq F l} {x : I → Fin l → K}
    (h : ∀ i, v.Enc (A i) (x i)) : v.Enc (∑ i, A i) (fun j => ∑ i, x i j) := by
  rw [Enc,map_sum,show (fun j => ∑ i, x i j) = ∑ i, x i by ext; simp]
  exact (sum_congr rfl fun i _ => h i).trans (map_sum (diagonalRingHom _ K) x univ).symm

/-- Totalized reciprocal in a split algebra. On a zero coordinate
the two outside factors set the answer to zero. -/
theorem reciprocal (h : v.Enc A x) (g : A^3 * L * A^3 = A^3) :
    v.Enc (A*L*A) (fun i => (x i)⁻¹) := by
  have he := congrArg v.read g
  rw [map_mul,map_mul,(h.pow 3)] at he
  rw [Enc,map_mul,map_mul,h]
  ext i j
  have hh := congrArg (fun M : Sq K l => M i j) he
  simp only [mul_diagonal,diagonal_mul,diagonal_apply] at hh ⊢
  by_cases hi : i = j
  · subst j
    simp only [↓reduceIte] at hh ⊢
    by_cases hz : x i = 0
    · simp [hz]
    apply mul_left_cancel₀ (pow_ne_zero 3 hz)
    rw [show x i ^ 3 * (x i)⁻¹ = x i ^ 2 by rw [show (3:ℕ) = 2+1 by rfl,pow_succ,
      mul_assoc, mul_inv_cancel₀ hz,mul_one]]
    apply mul_left_cancel₀ hz
    linear_combination hh
  · simp only [hi,↓reduceIte] at hh ⊢
    simp only [mul_eq_zero,pow_eq_zero_iff (by decide : (3:ℕ) ≠ 0)] at hh ⊢
    exact hh

end Enc
end Chart
end
end Delta
