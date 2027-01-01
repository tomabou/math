import FastLDMI.Audit.Refund.Counter

/-! # Exactly when an update costs less than its incoming reserve -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}

/-- The caller never branches on this predicate. It merely identifies
which operations will have positive unused credit. -/
def expires (q : Room d) (a : ℕ) (k : Command X) : Prop :=
  changes k = true ∧ a+1 = q.interval ∧ 1 < q.interval

/-- Derived entirely from the advancing counter and the command type.
Neither the posted amount nor the actual duration is inspected. -/
def loss (q : Room d) (a : ℕ) (k : Command X) : ℕ :=
  if changes k = true ∧ a+1 = q.interval then
    balance q a - (ordinary a k + 83 + 33*d.axis.len)
  else 0

omit [LinearOrder X] in
theorem maximum_write (a : ℕ) (k : Command X) : ordinary a k ≤ 122 + 8*a := by
  cases k <;> simp only [ordinary] <;> omega

theorem strictly_less (h : a+1 = q.interval) (v : 1 < q.interval) (k : Command X) :
    ordinary a k + 83 + 33*d.axis.len < balance q a := by
  have a₁ : 1 ≤ a := by omega
  have c := q.covers
  rw [← h,Nat.mul_add,Nat.mul_one] at c
  have d₁ : q.term ≤ q.term*a := Nat.le_mul_of_pos_right q.term a₁
  have t : 9 ≤ q.term :=
    (Nat.mul_le_mul (show 3 ≤ q.interval+1 by omega)
      (show 3 ≤ q.interval+1 by omega)).trans q.short
  have b := Nat.mul_le_mul_right a t
  have r := maximum_write a k
  rw [balance,Nat.mul_assoc]
  omega

theorem loss_pos (q : Room d) (a : ℕ) (k : Command X) :
    0 < loss q a k ↔ expires q a k := by
  unfold loss expires
  split
  next j =>
    by_cases v : 1 < q.interval
    · exact iff_of_true (Nat.sub_pos_of_lt (strictly_less j.2 v k)) ⟨j.1,j.2,v⟩
    have e : a = 0 := by omega
    rw [e,balance,Nat.mul_zero,Nat.zero_sub]
    omega
  next j => simp only [lt_self_iff_false,false_iff]; exact fun h => j ⟨h.1,h.2.1⟩

theorem loss_eq (q : Room d) (h : Good c) (v : c.edits < q.interval)
    (s : Workspace X) (k : Command X) :
    loss q c.edits k = balance q c.edits -
      ((step q c s k).events.length + balance q (advance q c.edits k)) := by
  by_cases g : changes k = true
  · rw [step_time q h s k g]
    simp only [loss,advance,surcharge,g,true_and,if_true]
    by_cases j : c.edits+1 = q.interval
    · simp only [if_pos j,if_neg (by omega : ¬ c.edits+1 < q.interval)]
      simp only [balance,Nat.mul_zero]
      omega
    · simp only [if_neg j,if_pos (by omega : c.edits+1 < q.interval)]
      simp only [balance,Nat.mul_add,Nat.mul_one]
      omega
  · simp [loss,advance,g]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
