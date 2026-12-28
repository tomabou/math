import GMP.NearCost.Batch

/-!
# Paying the complete batch at installation

All costs of switching to later numerical states have been included in
the opening amount. The motion line therefore has charge zero.
-/

namespace GMP.NearCost

open GMP.Panels GMP.Near

variable {n m k A j p e f : ℕ}

theorem unit_cast (hn : 0 < n)
    (lo : Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ)) :
    (unit n k j : ℝ) = Budget.scalar n (2*k+1) j := by
  rw [(Budget.close hn lo).1,unit,Engine.multiplier]
  split
  · rw [Nat.mul_one]
    rfl
  · rw [Nat.cast_mul,Nat.cast_pow]
    rfl

theorem volume (sh : Budget.Shape n m k)
    (lo : Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ)) :
    ((m*unit n k j : ℕ) : ℝ) ≤ Outer.rate n m j (2*k+1) := by
  rw [Outer.rate_near sh.vertices lo (Outer.below_sqrt sh.short),unit,← Nat.mul_assoc]
  exact Engine.low _ _ _ _

private theorem record {a x y : ℕ} {v : ℝ}
    (small : x ≤ a*y) (rate : (y : ℝ) ≤ v) : (x : ℝ) ≤ (a : ℝ)*v := by
  refine (Nat.cast_le.mpr small).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg _)

theorem paid (sh : Budget.Shape n m k)
    (lo : Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ))
    (base : p ≤ A*(m*unit n k j)) (entry : e ≤ A*unit n k j)
    (cost : f ≤ A*unit n k j) :
    Shelf.Invoice n m k j ((7*A+80 : ℕ) : ℝ) p e 0 (7*f+80) f := by
  have large (t : ℕ) : A*t ≤ (7*A+80)*t := Nat.mul_le_mul_right _ (by omega)
  have tariff : 7*f+80 ≤ (7*A+80)*unit n k j := by
    have high : 0 < unit n k j := (Time.width_pos sh.vertices).trans_le (width _ _ _)
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have scalar : (unit n k j : ℝ) ≤ Budget.scalar n (2*k+1) j :=
    (unit_cast sh.vertices lo).le
  refine ⟨record (base.trans (large _)) (volume sh lo),?_,
    record (entry.trans (large _)) scalar,?_,?_⟩
  · rw [Nat.cast_zero,Budget.motion_q sh.vertices lo]
    unfold Budget.qMove Time.W
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg (Nat.cast_nonneg _) _))
  · rw [(Budget.close sh.vertices lo (c := j)).2,Nat.cast_one,mul_one]
    exact record tariff scalar
  · rw [(Budget.close sh.vertices lo (c := j)).2,Nat.cast_one,mul_one]
    exact record (cost.trans (large _)) scalar

theorem invoice (A j : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {n m k p e f : ℕ},
    Budget.Shape n m k → Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ) →
    p ≤ A*(m*unit n k j) → e ≤ A*unit n k j → f ≤ A*unit n k j →
    Shelf.Invoice n m k j K p e 0 (7*f+80) f :=
  ⟨((7*A+80 : ℕ) : ℝ),Nat.cast_nonneg _,fun {_ _ _ _ _ _} => paid⟩

end GMP.NearCost
