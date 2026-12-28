import GMP.Time.Bands

/-!
# The square-root range

An integer inequality replaces the concavity estimate for the restart
count. It retains the savings from the individual table caps even
when some lengths have no successes. The weighted estimate sums all
bands without multiplying the final bound by a logarithm.
-/

namespace GMP.Time

noncomputable section

open Finset

theorem log_charge (t j : ℕ) :
    Nat.log 2 (max 1 t) * 4^j ≤ 2*j * 4^j + t := by
  by_cases h : Nat.log 2 (max 1 t) ≤ 2*j
  · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right ..)
  have ht : 1 ≤ t := by
    by_contra hn
    have hzero : t = 0 := by omega
    simp [hzero] at h
  let d := Nat.log 2 (max 1 t) - 2*j
  have he : d + 2*j = Nat.log 2 (max 1 t) := by unfold d; omega
  have hd : d * 4^j ≤ t := by
    calc
      _ ≤ 2^d * 4^j := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2^(Nat.log 2 (max 1 t)) := by
        rw [← he, pow_add, pow_mul]
        norm_num
      _ ≤ max 1 t := Nat.pow_log_le_self _ (by omega)
      _ = t := max_eq_right ht
  rw [← he, Nat.add_mul]
  omega

/-- Convergent moment of the geometric series of band sizes. -/
def moment (c : ℕ) : ℝ := ∑' j : ℕ, ((j : ℝ)+1)^c / 2^j

theorem summable_moment (c : ℕ) : Summable (fun j : ℕ => ((j : ℝ)+1)^c / 2^j) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one c
    (r := (1/2 : ℝ)) (by norm_num)
  have h' := ((summable_nat_add_iff 1).mpr h).mul_left 2
  refine h'.congr ?_
  intro j
  simp only [Nat.cast_add, Nat.cast_one, pow_succ, div_pow, one_pow]
  ring

theorem moment_nonneg (c : ℕ) : 0 ≤ moment c :=
  tsum_nonneg (fun _ => by positivity)

variable {n m j ℓ : ℕ} {A : Finset ℕ}

namespace Trace

variable (t : Trace n)

/-- For one length, a table count multiplied by the band capacity. -/
theorem near_one (hℓ : 0 < ℓ) (hX : (ℓ : ℝ) ≤ Real.sqrt n)
    (hj : band n ℓ = j) (sched : Restart.Schedule 1 (nearCap n ℓ) (t.tables ℓ)) :
    (t.tables ℓ).length * 4^j ≤ (2*j+3) * 4^j + 2 * t.wins ℓ := by
  have hfull := (Nat.mul_le_mul_left (Restart.filled (t.tables ℓ))
    (band_pow_le hℓ hX hj)).trans sched.full_le
  have hsmall := Nat.mul_le_mul_right (4^j) (sched.under_le (by decide))
  have hlog := log_charge (Restart.total (t.tables ℓ)) j
  rw [Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul] at hsmall
  unfold wins
  rw [Restart.length_eq, Nat.add_mul, Nat.add_mul]
  omega

theorem band_wins (hn : 0 < n) (hpos : ∀ i ∈ A, 0 < i) (hj : ∀ i ∈ A, band n i = j) :
    ∑ i ∈ A, (t.wins i : ℝ) ≤ Real.sqrt n * 2^(j+1) := by
  have hx : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hp : 0 < (2:ℝ)^(j+1) := by positivity
  apply le_of_mul_le_mul_right _ (div_pos hx hp)
  calc
    _ ≤ (n : ℝ) := t.weighted_wins (div_pos hx hp).le hpos
      (fun i hi => (band_lower (hpos i hi) (hj i hi)).le)
    _ = _ := by
      rw [mul_assoc, mul_div_cancel₀ _ hp.ne', ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem sum_band (hn : 0 < n) (hpos : ∀ i ∈ A, 0 < i)
    (hX : ∀ i ∈ A, (i : ℝ) ≤ Real.sqrt n) (hj : ∀ i ∈ A, band n i = j)
    (sched : ∀ i ∈ A, Restart.Schedule 1 (nearCap n i) (t.tables i)) :
    ∑ i ∈ A, ((t.tables i).length : ℝ) ≤
      7 * ((j:ℝ)+1) * Real.sqrt n / 2^j := by
  have hc : (A.card : ℝ) ≤ Real.sqrt n / 2^j :=
    length_count (by positivity) hpos
      (fun i hi => band_upper (hpos i hi) (hX i hi) (hj i hi))
  have hw := t.band_wins hn hpos hj
  have he : Real.sqrt n / 2^j * 4^j = Real.sqrt n * 2^j := by
    rw [← two_pow_sq, sq]
    field_simp
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 4^j)
  calc
    _ ≤ ∑ i ∈ A, ((2*(j:ℝ)+3) * 4^j + 2 * t.wins i) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      exact_mod_cast t.near_one (hpos i hi) (hX i hi) (hj i hi) (sched i hi)
    _ = (A.card : ℝ) * ((2*(j:ℝ)+3) * 4^j) + 2 * ∑ i ∈ A, (t.wins i : ℝ) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
    _ ≤ Real.sqrt n / 2^j * ((2*(j:ℝ)+3) * 4^j) + 2 * (Real.sqrt n * 2^(j+1)) := by
      gcongr
    _ = (2*(j:ℝ)+7) * (Real.sqrt n / 2^j * 4^j) := by
      rw [pow_succ]
      linear_combination -4 * he
    _ ≤ 7 * ((j:ℝ)+1) * (Real.sqrt n / 2^j * 4^j) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    _ = _ := by ring

/-- Any fixed power of the band index can be paid without a factor
depending on the number of bands. -/
theorem sum_near (c : ℕ) (hn : 0 < n) (hpos : ∀ i ∈ A, 0 < i)
    (hX : ∀ i ∈ A, (i : ℝ) ≤ Real.sqrt n)
    (sched : ∀ i ∈ A, Restart.Schedule 1 (nearCap n i) (t.tables i)) :
    ∑ i ∈ A, ((t.tables i).length : ℝ) * ((band n i : ℝ)+1)^c ≤
      7 * Real.sqrt n * moment (c+1) := by
  let S := A.image (band n)
  have hmap : ∀ i ∈ A, band n i ∈ S := fun i hi => mem_image_of_mem (band n) hi
  rw [← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ j ∈ S, 7 * Real.sqrt n * (((j:ℝ)+1)^(c+1) / 2^j) := by
      apply sum_le_sum
      intro j _
      let F := A.filter (fun i => band n i = j)
      have hF : ∀ i ∈ F, i ∈ A := fun i hi => (mem_filter.mp hi).1
      have hj : ∀ i ∈ F, band n i = j := fun i hi => (mem_filter.mp hi).2
      have hct := t.sum_band hn (fun i hi => hpos i (hF i hi))
        (fun i hi => hX i (hF i hi)) hj (fun i hi => sched i (hF i hi))
      calc
        _ = (∑ i ∈ F, ((t.tables i).length : ℝ)) * ((j:ℝ)+1)^c := by
          rw [sum_mul]
          apply sum_congr rfl
          intro i hi
          rw [hj i hi]
        _ ≤ 7 * ((j:ℝ)+1) * Real.sqrt n / 2^j * ((j:ℝ)+1)^c :=
          mul_le_mul_of_nonneg_right hct (by positivity)
        _ = _ := by rw [pow_succ]; ring
    _ = 7 * Real.sqrt n * ∑ j ∈ S, ((j:ℝ)+1)^(c+1) / 2^j := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((summable_moment (c+1)).sum_le_tsum S (fun _ _ => by positivity)) (by positivity)

end Trace

end

end GMP.Time
