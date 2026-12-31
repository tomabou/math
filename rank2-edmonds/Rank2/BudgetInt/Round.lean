import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-! Executable dyadic rounding for a rational exponent. The base-two
logarithm and the division are both integer operations. The unused case
s = 0 has a total implementation but no approximation claim. -/
set_option autoImplicit false
namespace Rank2.Synth

variable {n p m r s : ℕ}

/-- A single power of two above the desired value. -/
def rounded (n r s : ℕ) : ℕ :=
  2 ^ (((Nat.log 2 n+1)*r)/s + 1)

theorem rounded_nat (hn : 0 < n) (r : ℕ) (hs : 0 < s) :
    n^r ≤ rounded n r s ^ s ∧
    rounded n r s ^ s ≤ 2^(r+s)*n^r := by
  let a := Nat.log 2 n
  let t := (a+1)*r
  have hl : n ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hu : 2^a ≤ n := Nat.pow_log_le_self 2 hn.ne'
  change n^r ≤ (2^(t/s+1))^s ∧ (2^(t/s+1))^s ≤ _
  rw [← pow_mul,Nat.succ_mul]
  constructor
  · refine (Nat.pow_le_pow_left hl r).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.lt_div_mul_add hs).le
  · calc
      _ ≤ 2^(t+s) := Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
      _ = 2^(r+s)*(2^a)^r := by
        rw [← pow_mul,← pow_add,show t+s = r+s+a*r by unfold t;ring]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu r)

theorem rounded_spec (hn : 0 < n) (r : ℕ) (hs : 0 < s) :
    (n:ℝ)^((r:ℝ)/s) ≤ (rounded n r s:ℝ) ∧
    (rounded n r s:ℝ) ≤ (2:ℝ)^((r:ℝ)/s+1)*(n:ℝ)^((r:ℝ)/s) := by
  obtain ⟨hl,hu⟩ := rounded_nat hn r hs
  have he : ((r:ℝ)/s)*s = r := div_mul_cancel₀ _ (by positivity)
  have hl' : ((n:ℝ)^((r:ℝ)/s))^s = (n:ℝ)^r := by
    rw [← Real.rpow_mul_natCast (by positivity),he,Real.rpow_natCast]
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hs.ne').mp
    rw [hl']
    exact_mod_cast hl
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hs.ne').mp
    rw [mul_pow,hl',← Real.rpow_mul_natCast (by norm_num),add_mul,he,one_mul,
      ← Nat.cast_add,Real.rpow_natCast]
    exact_mod_cast hu

end Rank2.Synth
