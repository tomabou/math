import GMP.Time.Trace

/-!
# Batch caps below the critical range

For J2 and J3 the exponent p in the cap is respectively 1/2 and 2/5.
We pay a full table out of the harmonic mass of its successes. This
avoids any assumption about the number of occupied dyadic intervals.
-/

namespace GMP.Time

noncomputable section

/-- Unrounded cap for the two intermediate regimes. -/
def quota (n ℓ : ℕ) (p : ℝ) : ℝ := (scale n (63/64) / ℓ) ^ p

/-- The floor used by the two intermediate regimes. -/
def cap (n ℓ : ℕ) (p : ℝ) : ℕ := ⌊quota n ℓ p⌋₊

/-- Exponent paid by full tables when the lower cutoff is n^a. -/
def fullExponent (a p : ℝ) : ℝ := 1 - 63/64 * p - a * (1-p)

variable {n ℓ : ℕ} {a p q : ℝ}

theorem quota_nonneg (n ℓ : ℕ) (p : ℝ) : 0 ≤ quota n ℓ p :=
  Real.rpow_nonneg (div_nonneg (scale_nonneg _ _) (Nat.cast_nonneg _)) _

theorem quota_one (hn : 0 < n) (hℓ : 0 < ℓ) (hp : 0 ≤ p)
    (hx : (ℓ : ℝ) ≤ scale n (1/2)) : 1 ≤ quota n ℓ p := by
  refine Real.one_le_rpow ((le_div_iff₀ (by positivity : (0:ℝ) < ℓ)).mpr ?_) hp
  rw [one_mul]
  exact hx.trans (scale_mono hn (by norm_num))

theorem cap_pos (hn : 0 < n) (hℓ : 0 < ℓ) (hp : 0 ≤ p)
    (hx : (ℓ : ℝ) ≤ scale n (1/2)) : 0 < cap n ℓ p := by
  exact Nat.floor_pos.mpr (quota_one hn hℓ hp hx)

theorem quota_le_twice (hn : 0 < n) (hℓ : 0 < ℓ) (hp : 0 ≤ p)
    (hx : (ℓ : ℝ) ≤ scale n (1/2)) :
    quota n ℓ p ≤ 2 * (cap n ℓ p : ℝ) := by
  have h1 : (1 : ℝ) ≤ cap n ℓ p := by
    exact_mod_cast (show 1 ≤ cap n ℓ p from cap_pos hn hℓ hp hx)
  have ht : quota n ℓ p < (cap n ℓ p : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith

/-- The extra polynomial term in the cost of either intermediate
table is at most n, hence at most four times m after reduction. -/
theorem cap_budget (hn : 0 < n) (hℓ : 0 < ℓ) (hq : 0 ≤ q) (hpq : p * q = 1) :
    scale n (1/64) * ℓ * (cap n ℓ p : ℝ) ^ q ≤ n := by
  have hb : (cap n ℓ p : ℝ) ^ q ≤ scale n (63/64) / ℓ := by
    calc
      _ ≤ quota n ℓ p ^ q :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (quota_nonneg n ℓ p)) hq
      _ = _ := by
        unfold quota
        rw [← Real.rpow_mul (div_nonneg (scale_nonneg _ _) (Nat.cast_nonneg _)),
          hpq, Real.rpow_one]
  calc
    _ ≤ scale n (1/64) * ℓ * (scale n (63/64) / ℓ) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (scale_nonneg _ _) (Nat.cast_nonneg _))
    _ = scale n (1/64) * scale n (63/64) := by
      have h : (ℓ : ℝ) ≠ 0 := by positivity
      field_simp
    _ = n := by rw [scale_mul hn, show (1:ℝ)/64 + 63/64 = 1 by norm_num, scale_one]

theorem quota_factor (hn : 0 < n) (hℓ : 0 < ℓ) (p : ℝ) :
    (n : ℝ) / ℓ =
      quota n ℓ p * (scale n (1 - 63/64 * p) / (ℓ : ℝ) ^ (1-p)) := by
  unfold quota
  rw [Real.div_rpow (scale_nonneg _ _) (Nat.cast_nonneg _), scale_rpow,
    div_mul_div_comm, scale_mul hn, ← Real.rpow_add (by positivity : (0:ℝ) < ℓ),
    add_sub_cancel, add_sub_cancel, scale_one, Real.rpow_one]

theorem quota_ratio_le (hn : 0 < n) (hp : p ≤ 1) (ha : scale n a ≤ (ℓ : ℝ)) :
    scale n (1 - 63/64 * p) / (ℓ : ℝ) ^ (1-p) ≤ scale n (fullExponent a p) := by
  have h := Real.rpow_le_rpow (scale_nonneg _ _) ha (sub_nonneg.mpr hp)
  rw [scale_rpow] at h
  calc
    _ ≤ scale n (1 - 63/64 * p) / scale n (a * (1-p)) :=
      div_le_div_of_nonneg_left (scale_nonneg _ _) (scale_pos hn _) h
    _ = _ := scale_div hn _ _

theorem Trace.gap_by_cap (t : Trace n) (hn : 0 < n) (hℓ : 0 < ℓ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : scale n a ≤ (ℓ : ℝ))
    (hx : (ℓ : ℝ) ≤ scale n (1/2)) :
    (t.gap ℓ : ℝ) ≤ 2 * (cap n ℓ p : ℝ) * scale n (fullExponent a p) := by
  calc
    _ ≤ (n : ℝ) / ℓ := (le_div_iff₀ (by positivity : (0:ℝ) < ℓ)).mpr
      (by exact_mod_cast t.distance ℓ hℓ)
    _ = _ := quota_factor hn hℓ p
    _ ≤ _ := mul_le_mul (quota_le_twice hn hℓ hp hx) (quota_ratio_le hn hp' ha)
      (div_nonneg (scale_nonneg _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by positivity)

theorem Trace.full_charge (t : Trace n) (hn : 0 < n) (hℓ : 0 < ℓ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : scale n a ≤ (ℓ : ℝ))
    (hx : (ℓ : ℝ) ≤ scale n (1/2)) {K : ℕ}
    (sched : Restart.Schedule K (cap n ℓ p) (t.tables ℓ)) :
    (Restart.filled (t.tables ℓ) : ℝ) ≤ 2 * scale n (fullExponent a p) * t.charge ℓ := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (cap_pos hn hℓ hp hx) : (0:ℝ) < cap n ℓ p)
  calc
    _ ≤ (t.wins ℓ : ℝ) := by unfold Trace.wins; exact_mod_cast sched.full_le
    _ ≤ (t.gap ℓ : ℝ) * t.charge ℓ := t.pay_wins hℓ
    _ ≤ 2 * (cap n ℓ p : ℝ) * scale n (fullExponent a p) * t.charge ℓ :=
      mul_le_mul_of_nonneg_right (t.gap_by_cap hn hℓ hp hp' ha hx) (t.charge_nonneg hℓ)
    _ = _ := by ring

theorem j2_exponent : fullExponent (1/8) (1/2) = 57/128 := by
  norm_num [fullExponent]

theorem j3_exponent : fullExponent (3/13) (2/5) = 6/13 + 1/160 := by
  norm_num [fullExponent]

end

end GMP.Time
