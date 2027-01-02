import NR15.Tier.SignedTerminal

/-! A unique ordinary optimum persists at every intermediate signed
digit, even with the least significant membership marks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Shift.Task
open NR53 NR53.Phase NR53.Wedge NR15.Digit Finset
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] (t : Task F)
  {σ : ℝ} (s : Passes F σ) {J : Selection t.x.pairs}

theorem margin (h : t.Unique) (b : CompletePairs t.x.matrix J) (n : J ≠ t.seed) :
    (t.x.rows:ℤ) < cost t.raw J - cost t.raw t.seed := by
  have u : t.seed ∆ (t.seed ∆ J) = J := symmDiff_symmDiff_cancel_left ..
  have p := t.flips (t.seed ∆ J)
  rw [offset,u] at p
  have w := Int.add_one_le_of_lt (h _ b n)
  have v := mul_le_mul_of_nonneg_left (show 1 ≤ cost t.x.weight J - cost t.x.weight t.seed by omega)
    (Int.natCast_nonneg (factor t.x.rows))
  have k := t.cap b
  rw [mul_one] at v
  have g : (factor t.x.rows : ℤ) = 4*(t.x.rows+1) := by simp [factor]
  omega

theorem marked (k : ℕ) (a : Carry F) (J : Selection t.x.pairs) :
    cost (currentCost (t.frame (k+1)) a) J =
      4*((2:ℤ)^k * cost t.raw J) - 4*cost (mark (fun i => decide (i ∈ t.x.decode a.2.1))) J := by
  let c : Fin t.x.pairs → ℤ := (t.frame (k+1)).weight
  change cost (workCost c (fun i => decide (i ∈ t.x.decode a.2.1))) J = _
  have e : c = fun i => (2:ℤ)^k * t.raw i := by
    funext i
    exact t.frame_fee k i
  rw [work_formula,e]
  simp only [cost,mul_sum]

theorem intermediate (h : t.Unique) (k : ℕ) (a : Carry F)
    (b : CompletePairs t.x.matrix J) (n : J ≠ t.seed) :
    cost (currentCost (t.frame (k+1)) a) t.seed <
      cost (currentCost (t.frame (k+1)) a) J := by
  have m := mark_bounds (fun i => decide (i ∈ t.x.decode a.2.1)) J
  have u := mark_bounds (fun i => decide (i ∈ t.x.decode a.2.1)) t.seed
  have p := t.margin h b n
  have d := mul_le_mul_of_nonneg_right (show 1 ≤ (2:ℤ)^k by exact one_le_pow₀ (by decide))
    (show 0 ≤ cost t.raw J - cost t.raw t.seed by omega)
  rw [one_mul,mul_sub] at d
  rw [t.marked,t.marked]
  have f := b.2
  omega

theorem stable_each (h : t.Unique) (k : ℕ) :
    t.x.decode (t.current s k).1 = t.seed := by
  cases k with
  | zero => rfl
  | succ k =>
    obtain ⟨b,v⟩ := Stamp.optimal (t.carried s (k+1)).property.2.1
    by_contra n
    exact (t.intermediate h k (t.current s (k+1)) b n).not_ge (v _ t.stamp.basis)

end NR15.Tier.Shift.Task
