import NR53.Problem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Finite depth for the two types of price problems.  The depth fixes the
algorithm before the dimensions are supplied.  All comparison thresholds
are ratios of natural numbers, represented by their numerator and denominator.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Cost

/-- Denominator of the excess, paired with the numerator 2^d. -/
def denom : ℕ → ℕ
  | 0 => 2
  | d+1 => 3*denom d + 2*2^d

def beta (d : ℕ) : ℝ := 3/2 + (2:ℝ)^d / (denom d:ℝ)

/-- Threshold exponent when a child of depth d is used. -/
def cutNum (d : ℕ) := 3*denom d
def cutoff (d : ℕ) : ℝ := (cutNum d:ℝ) / (denom (d+1):ℝ)

theorem denom_pos (d : ℕ) : 0 < denom d := by
  cases d <;> simp only [denom] <;> positivity

theorem denom_exact (d : ℕ) : denom d + 2*2^d = 4*3^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [denom,pow_succ,pow_succ]
    omega

theorem denom_growth (d : ℕ) : (d+2)*2^d ≤ denom d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [denom,pow_succ]
    linarith only [ih,Nat.zero_le (d*2^d)]

theorem cutNum_le (d : ℕ) : cutNum d ≤ denom (d+1) := by
  rw [cutNum,denom]; omega

@[simp] theorem beta_zero : beta 0 = 2 := by norm_num [beta,denom]

theorem beta_gt (d : ℕ) : 3/2 < beta d := by
  have := denom_pos d
  unfold beta
  exact lt_add_of_pos_right _ (by positivity)

theorem beta_upper (d : ℕ) : beta d ≤ 3/2 + 1/((d:ℝ)+2) := by
  have h := denom_pos d
  unfold beta
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast denom_growth d

theorem beta_le (d : ℕ) : beta d ≤ 2 := by
  have v := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    (by simp : (2:ℝ) ≤ (d:ℝ)+2)
  linarith only [v,beta_upper d]

theorem cutoff_pos (d : ℕ) : 0 < cutoff d := by
  have := denom_pos d
  have := denom_pos (d+1)
  unfold cutoff cutNum
  positivity

theorem cutoff_le (d : ℕ) : cutoff d ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast cutNum_le d) (by positivity)

theorem cutoff_equilibrium (d : ℕ) : cutoff d * beta d = 3/2 := by
  have q : (0:ℝ) < denom d := by exact_mod_cast denom_pos d
  have j : (0:ℝ) < denom (d+1) := by exact_mod_cast denom_pos (d+1)
  unfold cutoff beta
  field_simp
  simp only [cutNum,denom,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  ring

theorem cutoff_lower (d : ℕ) : 3/4 ≤ cutoff d := by
  have h := mul_le_mul_of_nonneg_left (beta_le d) (cutoff_pos d).le
  linarith only [cutoff_equilibrium d,h]

theorem beta_nonrecursive (d : ℕ) : 5/2 - cutoff d = beta (d+1) := by
  have j : (0:ℝ) < denom (d+1) := by exact_mod_cast denom_pos (d+1)
  unfold cutoff beta
  field_simp
  simp only [cutNum,denom,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  ring

theorem beta_recursive (d : ℕ) :
    1 + cutoff d * (beta d - 1) = beta (d+1) := by
  linarith only [cutoff_equilibrium d,beta_nonrecursive d]

theorem beta_explicit (d : ℕ) :
    beta d = 3/2 + 1 / (4*((3:ℝ)/2)^d - 2) := by
  have q : (0:ℝ) < denom d := by exact_mod_cast denom_pos d
  have e : (denom d:ℝ) + 2*2^d = 4*3^d := by exact_mod_cast denom_exact d
  have j : 4*((3:ℝ)/2)^d - 2 = (denom d:ℝ) / 2^d := by
    rw [div_pow]
    field_simp
    linarith only [e]
  unfold beta
  rw [j,div_div_eq_mul_div,one_mul]

theorem depth {ε : ℝ} (p : 0 < ε) : ∃ d : ℕ, beta d < 3/2 + ε := by
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  refine ⟨d,(beta_upper d).trans_lt (add_lt_add_right ?_ _)⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ p] at hd
  linarith

/-- Finite induction for an algorithm family proved with positive
slack, with the local non-recursive and child prices kept separate. -/
theorem improve {P : ℝ → Prop}
    (start : ∀ μ : ℝ, 0 < μ → P (2+μ))
    (step : ∀ (d : ℕ) (μ : ℝ), 0 < μ →
      P (beta d + μ/2) → P (beta (d+1) + μ)) {ε : ℝ} (p : 0 < ε) :
    P (3/2+ε) := by
  have ind (d : ℕ) : ∀ μ : ℝ, 0 < μ → P (beta d+μ) := by
    induction d with
    | zero => simpa only [beta_zero] using start
    | succ d ih =>
      intro μ h
      exact step d μ h (ih _ (by positivity))
  obtain ⟨d,hd⟩ := depth p
  simpa only [add_sub_cancel] using ind d _ (sub_pos.mpr hd)

end NR15.Cost
