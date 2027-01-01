import FastLDMI.Audit.Field.Thresholds

/-! The rectangular grid starts its threshold at one, instead of the
square bank's initial power. Its intermediate values have the same
polynomial size property. -/
namespace FastLDMI.Audit.FieldCheck
open MM

inductive FromOne (N L r : ℕ) : ℕ → ℕ → Prop
  | start : FromOne N L r r 1
  | next {j b : ℕ} : FromOne N L r (j+1) b → ¬ L ≤ b → FromOne N L r j (b*N)

variable {N k r L j b : ℕ}

theorem from_one (e : FromOne N L r j b) :
    ∃ i, i+j = r ∧ b = N^i := by
  induction e with
  | start => exact ⟨0,by omega,by rw [Nat.pow_zero]⟩
  | next _ _ ih =>
    obtain ⟨i,h,rfl⟩ := ih
    exact ⟨i+1,by omega,(Nat.pow_succ _ _).symm⟩

theorem grid_sizes (r : ℕ) (h : k ≤ N) :
    (∀ i ≤ r, (Bank.repeated k i).value ≤ (N+1)^r) ∧
    (∀ j a, FromOne N (Bank.repeated k r).value r j a → a ≤ (N+1)^r) := by
  constructor
  · intro i hi
    rw [Bank.repeated_eq]
    exact (Nat.pow_le_pow_left (h.trans (Nat.le_succ N)) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hi)
  · intro j a e
    obtain ⟨i,u,rfl⟩ := from_one e
    exact (Nat.pow_le_pow_left (Nat.le_succ N) i).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.le_add_right i j).trans u.le))

end FastLDMI.Audit.FieldCheck
