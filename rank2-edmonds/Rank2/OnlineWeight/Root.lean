import Rank2.OnlineBool.Search

set_option autoImplicit false
namespace Rank2.OnlineWeight
open Online
variable {d m : ℕ} {A B : Wire}

/-- The first positive integer whose fourth power exceeds n.
The loop tests one candidate at a time, never calling sqrt at run time. -/
def advance (n i : ℕ) : ℕ → Run ℕ
  | 0 => .step (i+1) 8
  | t+1 => if n < ((i+1)*(i+1))*((i+1)*(i+1)) then .step (i+1) 16
      else Online.tick (advance n (i+1) t) 16

theorem advance_ok (n i t : ℕ) (h : i ≤ n.sqrt.sqrt) (hu : n.sqrt.sqrt ≤ i+t) :
    (advance n i t).val = n.sqrt.sqrt+1 ∧ (advance n i t).work ≤ 16*t+8 ∧
    (advance n i t).peak = 0 := by
  induction t generalizing i with
  | zero =>
    simp [advance,Run.step]
    omega
  | succ t ih =>
    rw [advance]
    split
    · rename_i ht
      rw [← Nat.sqrt_lt,← Nat.sqrt_lt] at ht
      simp [Run.step]
      omega
    · rename_i ht
      rw [← Nat.sqrt_lt,← Nat.sqrt_lt] at ht
      obtain ⟨a,b,c⟩ := ih (i+1) (by omega) (by omega)
      simp [Online.tick,a,c]
      omega

def fourth (m : ℕ) := advance (width m) 0 (width m)

theorem fourth_ok (m : ℕ) :
    (fourth m).val = (width m).sqrt.sqrt+1 ∧ (fourth m).work ≤ listCost 1 m ∧
      (fourth m).peak = 0 := by
  obtain ⟨hv,hw,hh⟩ := advance_ok (width m) 0 (width m) (Nat.zero_le _)
    (by rw [zero_add];exact (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))
  refine ⟨hv,hw.trans ?_,hh⟩
  have hl : 24 ≤ 512 * limit m := by unfold limit;omega
  unfold listCost width
  rw [Nat.one_mul]
  exact le_trans (by omega) (Nat.mul_le_mul_right (m+1) hl)

end Rank2.OnlineWeight

