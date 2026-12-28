import GMP.Panels.Stamp

/-!
# Paying once for each maximal shell's list
-/

namespace GMP.Panels.Commit

open GMP.Shell Finset

variable {n : ℕ} {w : Policy} {m : Meta} {x H : ℕ}
  {a : Ledger} {o : Owners n}

def reserve (o : Owners n) (a : Ledger) (H : ℕ) :=
  if (terminal a H).2.2 then 0 else closeCost o H

def unspent (o : Owners n) (a : Ledger) :=
  ∑ H ∈ range a.size, reserve o a H

def spend (o : Owners n) (a : Ledger) (w : Policy) (m : Meta) :=
  if fresh a w m then closeCost o m.shell else 0

theorem reserve_eq (inside : ¬ m.kind < 3 → m.shell < a.size) (o : Owners n)
    (w : Policy) (x H : ℕ) :
    reserve o (record a w m x) H + (if H = m.shell then spend o a w m else 0) =
      reserve o a H := by
  unfold reserve spend
  rw [if_congr (record_closed inside) rfl rfl]
  by_cases e : H = m.shell
  · subst H
    cases k : fresh a w m with
    | true => simp [(fresh_info k).2.1]
    | false => simp
  · simp [e]

theorem unspent_eq (inside : ¬ m.kind < 3 → m.shell < a.size) (o : Owners n)
    (w : Policy) (x : ℕ) :
    unspent o (record a w m x) + spend o a w m = unspent o a := by
  have charge : spend o a w m = ∑ H ∈ range a.size, if H = m.shell then spend o a w m else 0 := by
    by_cases f : fresh a w m = true
    · rw [sum_ite_eq' _ m.shell]
      simp [inside (fresh_info f).1]
    · simp [spend,f]
  rw [charge,unspent,unspent,record_size,← sum_add_distrib]
  exact sum_congr rfl fun H _ => reserve_eq inside o w x H

theorem unspent_le (o : Owners n) (a : Ledger) :
    unspent o a ≤ 15*((∑ H ∈ range a.size, (o H).1.length) +
      (∑ H ∈ range a.size, (o H).2.length)) + 19*a.size := by
  unfold unspent
  calc
    _ ≤ ∑ H ∈ range a.size, closeCost o H := by
      apply sum_le_sum
      intro H _
      unfold reserve
      split <;> omega
    _ = _ := by
      simp only [closeCost,sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul]
      rw [Nat.mul_comm a.size]

end GMP.Panels.Commit
