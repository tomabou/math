import NR53.ScanIds
set_option autoImplicit false
noncomputable section
namespace NR15.Spur
open NR53
variable {k l n : ℕ} {e : Mem Bool}

def last (k : ℕ) (e : Mem Bool) := scan k (fun j s => if e j then j else s)

theorem end_max (a : k ≤ l) (b : l < n) (c : e l) : l ≤ last k e n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change l ≤ if e n then n else last k e n
    split
    · omega
    next w =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with h|h
      · subst l;contradiction
      exact ih h

theorem end_val (e : Mem Bool) (k n : ℕ) : last k e n = k ∨ (last k e n < n ∧ e (last k e n)) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [show last k e (n+1) = if e n then n else last k e n from rfl]
    split
    · next w => exact Or.inr ⟨Nat.lt_succ_self _,w⟩
    exact ih.imp_right (fun h => ⟨Nat.lt_succ_of_lt h.1,h.2⟩)

end NR15.Spur

