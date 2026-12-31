import Rank2.RationalExp.Input

/-! A short symbolic fraction bounds the signed numerator and denominator
of the actual rational. Both integral expressions are padded to the same
weight, so their clearing factor cancels exactly. -/
set_option autoImplicit false
namespace Rank2.Synth

variable {D H b c n p m : ℕ} {x : ℕ → ℚ} {y z : ℚ}

namespace RationalExp

private theorem signed (hd : z ≠ 0) (hz : Short b z) (hy : Short b (y*z)) :
    bits y ≤ b+2 := by
  obtain ⟨d,hD,rfl⟩ := hz
  obtain ⟨v,hv,he⟩ := hy
  have hp : 0 < d.natAbs := Int.natAbs_pos.mpr (by exact_mod_cast hd)
  rcases Int.natAbs_eq d with h|h
  · apply bits_of_scaled hp hD hv
    rw [h,Int.cast_natCast] at he
    exact he
  · apply bits_of_scaled hp hD (z := -v) (by simpa using hv)
    have hm : (d.natAbs:ℤ) = -d := by omega
    rw [← Int.cast_natCast,hm,Int.cast_neg,Int.cast_neg,mul_neg,he]

theorem Common.fraction (hx : Common x D H) (h : Fraction x b y) :
    bits y ≤ (H+1)*b + 2 := by
  obtain ⟨d,hd,hq,hr⟩ := h
  have h₁ : Short ((H+1)*b) (d*(D:ℚ)^b) := hx.integral hq
  have h₂ : Short ((H+1)*b) (y*d*(D:ℚ)^b) := hx.integral hr
  rw [mul_assoc] at h₂
  exact signed (mul_ne_zero hd (pow_ne_zero _ (Nat.cast_ne_zero.mpr hx.pos.ne'))) h₁ h₂

end RationalExp

/-- The length is that of the original factored pencil. The result
also covers an empty input and terms mentioning indices outside the
input range, which are evaluated at zero. -/
theorem fraction_bits {a : Data n p m ℚ} (h : Fraction (entriesOf a 0) b y) :
    bits y ≤ (inputLength a + 1) * b + 2 := by
  obtain ⟨_,hx⟩ := RationalExp.common a
  exact hx.fraction h

end Rank2.Synth
