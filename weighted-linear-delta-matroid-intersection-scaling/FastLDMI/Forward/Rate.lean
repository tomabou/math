import FastLDMI.Redo.Main

/-! # Pivot costs in the same dimensions as the rebuild -/
namespace FastLDMI.Forward
open MM MM.Schur Redo
noncomputable section
variable {B C S U ε : ℝ} {N n M u a H k : ℕ} {g : Kernels}

def extra (n k M u : ℕ) : Adapt.Mode → ℕ
  | .short => n+1+M*k
  | .dense => (n+1)*u

def pivotCost (B C ε : ℝ) (N n k M u : ℕ) (mode : Adapt.Mode) :=
  TimeSplit.factor (MM.Schur.factor B C ε) ε N * (n+1) * extra n k M u mode

theorem pivot_bound (h : Scale g ε S U B C n n N H M u a) (l : k ≤ n)
    (K : Type) [Field K] (mode : Adapt.Mode) :
    compactBudget g.wide g.menu K n k ≤ pivotCost B C ε N n k M u mode := by
  have j : n+1 ≤ N := by have := h.size; omega
  have v := h.bank
  have p : 0 < MM.Schur.factor B C ε := by
    have := v.schur.pos
    have := v.menu.pos
    unfold MM.Schur.factor
    positivity
  have z : MM.Schur.factor B C ε * ((n+1:ℕ):ℝ)^ε ≤
      (TimeSplit.factor (MM.Schur.factor B C ε) ε N:ℝ) :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr j) v.positive.le) p.le).trans
      (Nat.le_ceil _)
  have b : Bank.roof (n+1) k ε ≤ ((n+1:ℕ):ℝ)^ε * ((n+1:ℕ):ℝ) * (extra n k M u mode:ℝ) := by
    cases mode
    · rw [extra,Nat.cast_add (n+1),Nat.cast_mul]
      exact TimeSplit.roof_thin (Nat.succ_pos n) (j.trans h.thin) _ _
    · rw [extra,Nat.cast_mul]
      exact TimeSplit.roof_wide (Nat.succ_pos n) (j.trans h.wide) (by omega) _
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold pivotCost
  rw [Nat.cast_mul,Nat.cast_mul]
  apply (compact_bound v.positive v.schur v.menu K l).trans
  apply (mul_le_mul_of_nonneg_left b p.le).trans
  rw [← mul_assoc,← mul_assoc]
  gcongr

end
end FastLDMI.Forward
