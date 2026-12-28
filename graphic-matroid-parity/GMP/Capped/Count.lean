import GMP.Capped.Policy

/-!
# Harmonic accounting with the smaller cap

The distance bound gives gap ≤ 2 floor(n/ℓ²) ℓ throughout
the short range. Thus both cap candidates satisfy the same
harmonic estimate up to the common exponent 999/2000.
-/

namespace GMP.Capped

open GMP.Time Finset

variable {n ℓ : ℕ} {A : Finset ℕ} (t : Trace n)

theorem near_gap (hl : 0 < ℓ) (hx : (ℓ : ℝ) ≤ Real.sqrt n) :
    t.gap ℓ ≤ 2*nearCap n ℓ*ℓ := by
  have hp := nearCap_pos hl hx
  have less : n < (nearCap n ℓ+1)*ℓ^2 :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < ℓ^2)).mp (Nat.lt_succ_self _)
  apply Nat.le_of_mul_le_mul_right _ hl
  rw [Nat.mul_assoc _ ℓ ℓ,← sq]
  exact ((t.distance ℓ hl).trans less.le).trans (Nat.mul_le_mul_right _ (by omega))

theorem third_gap (hn : 0 < n) (hl : 0 < ℓ)
    (ha : scale n (3/13) ≤ (ℓ : ℝ)) (hz : (ℓ : ℝ) ≤ scale n cutoff) :
    (t.gap ℓ : ℝ) ≤ 2 * (j3Cap n ℓ : ℝ) * scale n cutoff := by
  have hx := hz.trans (scale_mono hn (show cutoff ≤ 1/2 by norm_num [cutoff]))
  unfold j3Cap
  rcases le_total (Time.cap n ℓ (2/5)) (nearCap n ℓ) with le|le
  · rw [min_eq_left le]
    refine (t.gap_by_cap hn hl (p := 2/5) (by norm_num) (by norm_num) ha hx).trans ?_
    exact mul_le_mul_of_nonneg_left (scale_mono hn (by norm_num [fullExponent,cutoff]))
      (by positivity)
  rw [min_eq_right le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity))
  exact_mod_cast near_gap t hl (hx.trans_eq (scale_sqrt _))

theorem third_full (hn : 0 < n) (hl : 0 < ℓ)
    (ha : scale n (3/13) ≤ (ℓ : ℝ)) (hz : (ℓ : ℝ) ≤ scale n cutoff)
    (sched : Restart.Schedule 1 (j3Cap n ℓ) (t.tables ℓ)) :
    (Restart.filled (t.tables ℓ) : ℝ) ≤ 2 * scale n cutoff * t.charge ℓ := by
  have hx := hz.trans (scale_mono hn (show cutoff ≤ 1/2 by norm_num [cutoff]))
  have pos : 0 < j3Cap n ℓ :=
    lt_min (Time.cap_pos hn hl (by norm_num) hx) (nearCap_pos hl (hx.trans_eq (scale_sqrt _)))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr pos : (0:ℝ) < j3Cap n ℓ)
  calc
    _ ≤ (t.wins ℓ : ℝ) := by unfold Trace.wins; exact_mod_cast sched.full_le
    _ ≤ (t.gap ℓ : ℝ) * t.charge ℓ := t.pay_wins hl
    _ ≤ 2 * (j3Cap n ℓ : ℝ) * scale n cutoff * t.charge ℓ :=
      mul_le_mul_of_nonneg_right (third_gap t hn hl ha hz) (t.charge_nonneg hl)
    _ = _ := by ring

theorem count_j3 (hn : 0 < n) (hpos : ∀ i ∈ A, 0 < i)
    (ha : ∀ i ∈ A, scale n (3/13) ≤ (i : ℝ)) (hz : ∀ i ∈ A, (i : ℝ) ≤ scale n cutoff)
    (sched : ∀ i ∈ A, Restart.Schedule 1 (j3Cap n i) (t.tables i)) :
    ∑ i ∈ A, ((t.tables i).length : ℝ) ≤ 8 * scale n cutoff * W n := by
  have hs := scale_nonneg n cutoff
  have under := t.sum_under (K := fun _ => 1) (B := j3Cap n) (u := 0) hn
    hpos hz (fun _ _ => by decide) (fun _ _ => by simp) sched
  rw [add_zero] at under
  have full : ∑ i ∈ A, (Restart.filled (t.tables i) : ℝ) ≤ 4 * scale n cutoff * W n := by
    calc
      _ ≤ ∑ i ∈ A, 2 * scale n cutoff * t.charge i :=
        sum_le_sum (fun i hi => third_full t hn (hpos i hi) (ha i hi) (hz i hi) (sched i hi))
      _ = 2 * scale n cutoff * (∑ i ∈ A, t.charge i) := (mul_sum _ _ _).symm
      _ ≤ 2 * scale n cutoff * (2 * W n) :=
        mul_le_mul_of_nonneg_left (t.sum_charge hn hpos) (by positivity)
      _ = _ := by ring
  simp_rw [Restart.length_eq, Nat.cast_add]
  rw [sum_add_distrib]
  linarith only [full,under]

end GMP.Capped
