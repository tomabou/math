import Rank2.InputLength

/-! Usual unreduced numerator and denominator for each field operation.
The zero-divisor branch agrees with the explicit test in Arith.eval. -/
set_option autoImplicit false
namespace Rank2.Precision

def length (x : ℚ) : ℕ := 1+x.num.natAbs.size+x.den.size

def pair (o : Arith) (x y : ℚ) : ℤ × ℤ :=
  match o with
  | .add => (x.num*y.den + y.num*x.den,(x.den:ℤ)*y.den)
  | .sub => (x.num*y.den - y.num*x.den,(x.den:ℤ)*y.den)
  | .mul => (x.num*y.num,(x.den:ℤ)*y.den)
  | .div => if y = 0 then (0,1) else (x.num*y.den,(x.den:ℤ)*y.num)

theorem nonzero (o : Arith) (x y : ℚ) : (pair o x y).2 ≠ 0 := by
  cases o <;> simp only [pair]
  · exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)
  · exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)
  · exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)
  · split
    · exact one_ne_zero
    · next h =>
      exact mul_ne_zero (by exact_mod_cast x.den_ne_zero) (Rat.num_ne_zero.mpr h)

theorem exact_value (o : Arith) (x y : ℚ) :
    Rat.divInt (pair o x y).1 (pair o x y).2 = o.eval x y := by
  have hx : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den:ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  rw [Rat.divInt_eq_div]
  cases o with
  | add =>
    simp only [pair,Arith.eval,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    rw [mul_comm (y.num:ℚ) (x.den:ℚ),← div_add_div _ _ hx hy, Rat.num_div_den, Rat.num_div_den]
  | sub =>
    simp only [pair,Arith.eval,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    rw [mul_comm (y.num:ℚ) (x.den:ℚ),← div_sub_div _ _ hx hy, Rat.num_div_den, Rat.num_div_den]
  | mul =>
    simp only [pair,Arith.eval,Int.cast_mul,Int.cast_natCast]
    rw [← div_mul_div_comm, Rat.num_div_den, Rat.num_div_den]
  | div =>
    by_cases h : y = 0
    · simp [pair,Arith.eval,h]
    simp only [pair,h,Arith.eval,↓reduceIte,Int.cast_mul,Int.cast_natCast]
    rw [← div_mul_div_comm,Rat.num_div_den,← inv_div,Rat.num_div_den,div_eq_mul_inv]

theorem lengths (x : ℚ) : bits x ≤ length x ∧ length x ≤ bits x + bits x := by
  unfold bits length; omega

theorem data_terms {x : ℚ} {b : ℕ} (h : bits x ≤ b) :
    x.num.natAbs < 2^b ∧ (x.den:ℤ).natAbs < 2^b := by
  unfold bits at h
  exact ⟨Nat.size_le.mp (by omega),by rw [Int.natAbs_natCast]; exact Nat.size_le.mp (by omega)⟩

theorem times {x y : ℤ} {b : ℕ} (hx : x.natAbs < 2^b) (hy : y.natAbs < 2^b) :
    (x*y).natAbs < 2^(b+b) := by
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_lt_mul'' hx hy

theorem unreduced {x y : ℚ} {b : ℕ} (hx : bits x ≤ b) (hy : bits y ≤ b)
    (o : Arith) : (pair o x y).1.natAbs.size ≤ 2*b+1 ∧
                   (pair o x y).2.natAbs.size ≤ 2*b+1 := by
  obtain ⟨h₁,h₂⟩ := data_terms hx
  obtain ⟨h₃,h₄⟩ := data_terms hy
  have h₅ := times h₁ h₄
  have h₆ := times h₃ h₂
  have h₇ := times h₂ h₄
  have h₈ := times h₁ h₃
  have h₉ := times h₂ h₃
  have ha := Int.natAbs_add_le (x.num * y.den) (y.num * x.den)
  have hs := Int.natAbs_sub_le (x.num * y.den) (y.num * x.den)
  have hw : 0 < 2^(b+b) := by positivity
  rw [Nat.size_le,Nat.size_le,two_mul,pow_succ]
  cases o <;> simp only [pair] <;> try omega
  split <;> simp only [Int.natAbs_one,Int.natAbs_zero] <;> omega

end Rank2.Precision
