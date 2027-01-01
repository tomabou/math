import FastLDMI.Audit.Refund.History

/-! # A strict criterion for equality of raw writes and settlements -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}

def writes : Requests X → ℕ
  | [] => 0
  | (k,_)::l => (if changes k then 1 else 0) + writes l

theorem advance_lt (q : Room d) (h : a < q.interval) (k : Command X) :
    advance q a k < q.interval := by
  have v := q.positive
  unfold advance
  split_ifs <;> omega

theorem lossless_iff (q : Room d) (h : a < q.interval) (l : Requests X) :
    (losses q a l).sum = 0 ↔ q.interval = 1 ∨ a + writes l < q.interval := by
  induction l generalizing a with
  | nil => exact iff_of_true rfl (Or.inr h)
  | cons i l ih =>
    obtain ⟨k,s⟩ := i
    have e : loss q a k = 0 ↔ ¬ expires q a k := by
      rw [← loss_pos]
      omega
    have p := q.positive
    rw [losses,writes,List.sum_cons,Nat.add_eq_zero_iff,
      ih (advance_lt q h k),e,expires,advance]
    by_cases j : changes k = true
    · simp only [j,true_and,if_true]
      split <;> omega
    · simp [j]

variable [Fintype X]

theorem unspent_iff (h : Tracks c u) (l : Requests X) :
    (history q c l).events.length < (amounts u l).sum ↔
    1 < q.interval ∧ q.interval ≤ c.edits + writes l := by
  have p := q.positive
  have z := (history_eq h l).2.2.1
  have e := lossless_iff q (age_lt h) l
  omega

theorem additivity (h : Tracks c u) (l : Requests X) :
    (amounts u l).sum = Credit.settled u.credit (bills u l).1.credit (bills u l).2.2.sum :=
  by rw [Credit.settled,← (history_eq h l).2.2.2,Nat.add_sub_cancel]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
