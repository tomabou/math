import GMP.Capped.Split

/-!
# The preparation cost summed over successful commitments

Use the progress and distance fields of the actual time trace.
No quota or condition on a filled table is needed here.
-/

namespace GMP.ContactSum

open GMP.Time Finset

variable {n : ℕ} (t : Trace n)

/-- Keep the remaining deficit weighted by the square of the
last length. Its weight increases by at most twice the vertex
count when we move to the next length. -/
theorem telescope (r : ℕ) :
    (∑ i ∈ Icc 1 r, i^2 * t.wins i) + r^2 * t.gap (r+1) ≤ 2*n*r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := Nat.mul_le_mul_left ((r+1)^2) (t.spent (r+1) (by omega))
    change (r+1)^2 * (t.wins (r+1) + t.gap (r+1+1)) ≤ (r+1)^2 * t.gap (r+1) at step
    have rise : (r+1)^2 * t.gap (r+1) ≤ r^2 * t.gap (r+1) + 2*n := by
      have dist := t.distance (r+1) (by omega)
      nlinarith only [dist, Nat.zero_le (t.gap (r+1))]
    rw [sum_Icc_succ_top (by omega), Nat.mul_succ (2*n)]
    rw [Nat.mul_add] at step
    omega

/-- This covers the third range, and in fact any subset of
positive lengths through the cutoff. -/
theorem within {r : ℕ} {A : Finset ℕ} (h : A ⊆ Icc 1 r) :
    (∑ i ∈ A, i^2 * t.wins i) ≤ 2*n*r := by
  refine (sum_le_sum_of_subset_of_nonneg (f := fun i => i^2 * t.wins i)
    h (fun i _ _ => Nat.zero_le _)).trans ?_
  exact (Nat.le_add_right _ _).trans (telescope t r)

theorem third (hn : 0 < n) :
    (∑ i ∈ Capped.active n, i^2 * t.wins i) ≤
      2*n*⌊scale n cutoff⌋₊ := by
  apply within
  intro i hi
  obtain ⟨mem,act⟩ := mem_filter.mp hi
  exact mem_Icc.mpr ⟨(mem_Icc.mp mem).1,
    Nat.le_floor (((Capped.third_iff hn).mp act).2)⟩

end GMP.ContactSum

