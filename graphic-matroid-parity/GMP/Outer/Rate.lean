import GMP.Outer.Code
import GMP.Accounting

/-!
# The pointwise cost bound for one table

This function is used in the proof only. The checked policy uses integer
comparisons. The five branches below agree with the five branches of
the U3 summation theorem.
-/

namespace GMP.Outer

open GMP.Time

noncomputable def rate (n m c ℓ : ℕ) : ℝ :=
  if (ℓ : ℝ) ≤ scale n (1/8) then hUnit n m c ℓ else
  if (ℓ : ℝ) ≤ scale n (3/13) then jUnit n m c ℓ (1/2) 2 else
  if (ℓ : ℝ) ≤ scale n cutoff then jUnit n m c ℓ (2/5) (5/2) else
  if (ℓ : ℝ) ≤ Real.sqrt n then qUnit n m c ℓ else search n m ℓ

variable {n m c ℓ : ℕ}

theorem rate_h (h : (ℓ : ℝ) ≤ scale n (1/8)) :
    rate n m c ℓ = hUnit n m c ℓ := by rw [rate,ite_eq_left h]

theorem rate_j2 (h₁ : scale n (1/8) < (ℓ : ℝ)) (h₂ : (ℓ : ℝ) ≤ scale n (3/13)) :
    rate n m c ℓ = jUnit n m c ℓ (1/2) 2 := by
  rw [rate,ite_eq_right h₁.not_ge,ite_eq_left h₂]

theorem rate_j3 (hn : 0 < n) (h₂ : scale n (3/13) < (ℓ : ℝ)) (h₃ : (ℓ : ℝ) ≤ scale n cutoff) :
    rate n m c ℓ = jUnit n m c ℓ (2/5) (5/2) := by
  have h₁ : scale n (1/8) < (ℓ : ℝ) := (scale_mono hn (by norm_num)).trans_lt h₂
  rw [rate,ite_eq_right h₁.not_ge,ite_eq_right h₂.not_ge,ite_eq_left h₃]

theorem rate_near (hn : 0 < n) (h₃ : scale n cutoff < (ℓ : ℝ)) (h₄ : (ℓ : ℝ) ≤ Real.sqrt n) :
    rate n m c ℓ = qUnit n m c ℓ := by
  have h₂ : scale n (3/13) < (ℓ : ℝ) := (scale_mono hn (by norm_num [cutoff])).trans_lt h₃
  have h₁ : scale n (1/8) < (ℓ : ℝ) := (scale_mono hn (by norm_num)).trans_lt h₂
  rw [rate,ite_eq_right h₁.not_ge,ite_eq_right h₂.not_ge,ite_eq_right h₃.not_ge,ite_eq_left h₄]

theorem rate_long (hn : 0 < n) (h₄ : Real.sqrt n < (ℓ : ℝ)) :
    rate n m c ℓ = search n m ℓ := by
  rw [← scale_sqrt] at h₄
  have h₃ : scale n cutoff < (ℓ : ℝ) := (scale_mono hn (by norm_num [cutoff])).trans_lt h₄
  have h₂ : scale n (3/13) < (ℓ : ℝ) := (scale_mono hn (by norm_num [cutoff])).trans_lt h₃
  have h₁ : scale n (1/8) < (ℓ : ℝ) := (scale_mono hn (by norm_num)).trans_lt h₂
  rw [rate,ite_eq_right h₁.not_ge,ite_eq_right h₂.not_ge,ite_eq_right h₃.not_ge,
    ← scale_sqrt,ite_eq_right h₄.not_ge]

theorem width_search (hm : 0 < m) (n ℓ : ℕ) : W n ≤ search n m ℓ := by
  have left : W n ≤ (m:ℝ)*W n := le_mul_of_one_le_left (W_nonneg _) (by exact_mod_cast hm)
  have := scale_nonneg n (1/4)
  exact left.trans (le_add_of_nonneg_right (by positivity))

theorem one_search (hn : 0 < n) (hm : 0 < m) (ℓ : ℕ) : 1 ≤ search n m ℓ :=
  (W_one hn).trans (width_search hm _ _)

theorem search_rate (n m c ℓ : ℕ) : search n m ℓ ≤ rate n m c ℓ := by
  have w := W_nonneg n
  have a := scale_nonneg n (1/64)
  have j := scale_nonneg n (1/4096)
  have b := scale_nonneg n (4/5)
  unfold rate
  split
  · exact le_add_of_nonneg_right (by positivity)
  split
  · exact le_add_of_nonneg_right (by positivity)
  split
  · exact le_add_of_nonneg_right (by positivity)
  split
  · unfold qUnit
    apply le_add_of_nonneg_right
    split
    · positivity
    unfold qSlow
    positivity
  exact le_rfl

theorem width_rate (hm : 0 < m) (n c ℓ : ℕ) : W n ≤ rate n m c ℓ :=
  (width_search hm n ℓ).trans (search_rate _ _ _ _)

theorem one_rate (hn : 0 < n) (hm : 0 < m) (c ℓ : ℕ) : 1 ≤ rate n m c ℓ :=
  (W_one hn).trans (width_rate hm _ _ _)

theorem below_sqrt (h : ℓ ≤ Nat.sqrt n) : (ℓ : ℝ) ≤ Real.sqrt n :=
  Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.le_sqrt'.mp h)

theorem above_sqrt (h : Nat.sqrt n < ℓ) : Real.sqrt n < (ℓ : ℝ) := by
  by_contra! le
  have sq := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp le
  exact h.not_ge (Nat.le_sqrt'.mpr (by exact_mod_cast sq))

end GMP.Outer
