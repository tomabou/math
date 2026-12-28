import GMP.Time.Caps

/-!
# Counting the short and intermediate tables

The H1 regime charges the length as a multiplier of each table.
J2 and J3 charge different real powers of the same quota and use
different underfilled-table rules. The common exponent 999/2000 is
strictly below 1/2.
-/

namespace GMP.Time

noncomputable section

open Finset

/-- Last exponent at which an arbitrary fixed power of log can be absorbed. -/
def cutoff : ℝ := 999 / 2000

namespace Trace

variable {n ℓ k b : ℕ} {A : Finset ℕ} (t : Trace n)

theorem under_bound (hn : 0 < n) (hℓ : 0 < ℓ) (hk : 0 < k)
    (sched : Restart.Schedule k b (t.tables ℓ)) :
    (Restart.under (t.tables ℓ) : ℝ) ≤ 4 * k * W n := by
  have hmax : max 1 (Restart.total (t.tables ℓ)) ≤ 2*n := by
    have := t.wins_le hℓ
    unfold wins at this
    omega
  have hlog : Nat.log 2 (max 1 (Restart.total (t.tables ℓ))) ≤ width n :=
    (Nat.log_mono_right hmax).trans (Nat.log_le_clog _ _)
  have hkw : k ≤ k * width n := Nat.le_mul_of_pos_right _ (width_pos hn)
  have hu := sched.under_le hk
  rw [Nat.mul_add, Nat.mul_one] at hu
  have := Nat.mul_le_mul_left k hlog
  have ht : Restart.under (t.tables ℓ) ≤ 4 * k * width n := by
    rw [Nat.mul_assoc]
    omega
  unfold W
  exact_mod_cast ht

theorem sum_under (hn : 0 < n) {K B : ℕ → ℕ} {a u : ℝ}
    (hpos : ∀ i ∈ A, 0 < i) (hA : ∀ i ∈ A, (i : ℝ) ≤ scale n a)
    (hk : ∀ i ∈ A, 0 < K i) (hu : ∀ i ∈ A, (K i : ℝ) ≤ scale n u)
    (sched : ∀ i ∈ A, Restart.Schedule (K i) (B i) (t.tables i)) :
    ∑ i ∈ A, (Restart.under (t.tables i) : ℝ) ≤ 4 * scale n (a+u) * W n := by
  have hW := W_nonneg n
  have hs := scale_nonneg n u
  calc
    _ ≤ ∑ _i ∈ A, 4 * scale n u * W n := by
      apply sum_le_sum
      intro i hi
      exact (t.under_bound hn (hpos i hi) (hk i hi) (sched i hi)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu i hi) (by norm_num)) hW)
    _ = (A.card : ℝ) * (4 * scale n u * W n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ scale n a * (4 * scale n u * W n) :=
      mul_le_mul_of_nonneg_right (length_count (scale_nonneg _ _) hpos hA) (by positivity)
    _ = _ := by rw [← scale_mul hn]; ring

/-- In the uncapped S range no table may be full. It is equivalent to
give the table the unattainable cap n + 1. -/
theorem sum_h1 (hn : 0 < n) (hpos : ∀ i ∈ A, 0 < i)
    (hA : ∀ i ∈ A, (i : ℝ) ≤ scale n (1/8))
    (sched : ∀ i ∈ A, Restart.Schedule i (n+1) (t.tables i)) :
    ∑ i ∈ A, ((t.tables i).length : ℝ) * (i * scale n (1/64)) ≤ 4 * scale n cutoff * W n := by
  have hU := t.sum_under (K := id) (B := fun _ => n+1) hn hpos hA hpos hA sched
  have hW := W_nonneg n
  calc
    _ ≤ ∑ i ∈ A, (Restart.under (t.tables i) : ℝ) * scale n (1/8+1/64) := by
      apply sum_le_sum
      intro i hi
      have hx := (sched i hi).full_le
      have ht := t.wins_le (hpos i hi)
      unfold wins at ht
      have hz : Restart.filled (t.tables i) = 0 := by
        by_contra hne
        have hm := Nat.le_mul_of_pos_left (n+1) (Nat.pos_of_ne_zero hne)
        omega
      rw [Restart.length_eq, hz, zero_add]
      rw [← scale_mul hn]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hA i hi) (scale_nonneg _ _)) (Nat.cast_nonneg _)
    _ = (∑ i ∈ A, (Restart.under (t.tables i) : ℝ)) * scale n (1/8+1/64) := (sum_mul _ _ _).symm
    _ ≤ (4 * scale n (1/8+1/8) * W n) * scale n (1/8+1/64) :=
      mul_le_mul_of_nonneg_right hU (scale_nonneg _ _)
    _ = 4 * scale n (1/8+1/8+(1/8+1/64)) * W n := by
      rw [← scale_mul hn (1/8+1/8) (1/8+1/64)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (scale_mono hn (by norm_num [cutoff])) (by norm_num)) hW

/-- The harmonic estimate for all full tables of either intermediate rule. -/
theorem sum_full (hn : 0 < n) {K : ℕ → ℕ} {a p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hpos : ∀ i ∈ A, 0 < i)
    (hA : ∀ i ∈ A, scale n a ≤ (i : ℝ))
    (hX : ∀ i ∈ A, (i : ℝ) ≤ scale n (1/2))
    (sched : ∀ i ∈ A, Restart.Schedule (K i) (cap n i p) (t.tables i)) :
    ∑ i ∈ A, (Restart.filled (t.tables i) : ℝ) ≤
      4 * scale n (fullExponent a p) * W n := by
  have hs := scale_nonneg n (fullExponent a p)
  calc
    _ ≤ ∑ i ∈ A, 2 * scale n (fullExponent a p) * t.charge i :=
      sum_le_sum (fun i hi => t.full_charge hn (hpos i hi) hp hp' (hA i hi)
        (hX i hi) (sched i hi))
    _ = 2 * scale n (fullExponent a p) * (∑ i ∈ A, t.charge i) := (mul_sum _ _ _).symm
    _ ≤ 2 * scale n (fullExponent a p) * (2 * W n) :=
      mul_le_mul_of_nonneg_left (t.sum_charge hn hpos) (by positivity)
    _ = _ := by ring

private theorem sum_intermediate (hn : 0 < n) {K : ℕ → ℕ} {a p u z : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hpos : ∀ i ∈ A, 0 < i)
    (hA : ∀ i ∈ A, scale n a ≤ (i : ℝ)) (hZ : ∀ i ∈ A, (i : ℝ) ≤ scale n z)
    (hz : z ≤ 1/2) (hk : ∀ i ∈ A, 0 < K i)
    (hu : ∀ i ∈ A, (K i : ℝ) ≤ scale n u)
    (hf : fullExponent a p ≤ cutoff) (hud : z + u ≤ cutoff)
    (sched : ∀ i ∈ A, Restart.Schedule (K i) (cap n i p) (t.tables i)) :
    ∑ i ∈ A, ((t.tables i).length : ℝ) ≤ 8 * scale n cutoff * W n := by
  have hX : ∀ i ∈ A, (i : ℝ) ≤ scale n (1/2) :=
    fun i hi => (hZ i hi).trans (scale_mono hn hz)
  have hF := t.sum_full hn hp hp' hpos hA hX sched
  have hU := t.sum_under (B := fun i => cap n i p) hn hpos hZ hk hu sched
  have step : ∀ y, y ≤ cutoff → 4 * scale n y * W n ≤ 4 * scale n cutoff * W n :=
    fun _ hy => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (scale_mono hn hy) (by norm_num)) (W_nonneg n)
  simp_rw [Restart.length_eq, Nat.cast_add]
  rw [sum_add_distrib]
  linarith only [hF.trans (step _ hf), hU.trans (step _ hud)]

theorem sum_j2 (hn : 0 < n) (hpos : ∀ i ∈ A, 0 < i)
    (hA : ∀ i ∈ A, scale n (1/8) ≤ (i : ℝ))
    (hZ : ∀ i ∈ A, (i : ℝ) ≤ scale n (3/13))
    (sched : ∀ i ∈ A, Restart.Schedule i (cap n i (1/2)) (t.tables i)) :
    ∑ i ∈ A, ((t.tables i).length : ℝ) ≤ 8 * scale n cutoff * W n :=
  t.sum_intermediate (K := id) (u := 3/13) (p := 1/2) hn (by norm_num) (by norm_num)
    hpos hA hZ (by norm_num) hpos hZ (by norm_num [cutoff, fullExponent])
    (by norm_num [cutoff]) sched

theorem sum_j3 (hn : 0 < n) (hpos : ∀ i ∈ A, 0 < i)
    (hA : ∀ i ∈ A, scale n (3/13) ≤ (i : ℝ))
    (hZ : ∀ i ∈ A, (i : ℝ) ≤ scale n cutoff)
    (sched : ∀ i ∈ A, Restart.Schedule 1 (cap n i (2/5)) (t.tables i)) :
    ∑ i ∈ A, ((t.tables i).length : ℝ) ≤ 8 * scale n cutoff * W n :=
  t.sum_intermediate (K := fun _ => 1) (u := 0) (p := 2/5) hn (by norm_num) (by norm_num)
    hpos hA hZ (by norm_num [cutoff]) (fun _ _ => by decide) (fun _ _ => by simp)
    (by norm_num [cutoff, fullExponent]) (by norm_num [cutoff]) sched

end Trace

end

end GMP.Time
