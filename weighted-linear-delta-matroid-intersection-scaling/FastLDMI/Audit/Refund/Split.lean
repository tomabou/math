import FastLDMI.Audit.Refund.Residue

/-! # Exact split of billed and settled amounts for the same call -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}

variable [Fintype X]

theorem shortfall (h : Tracks c u) (s : Workspace X) (k : Command X) :
    loss q c.edits k = u.credit -
      ((step q c s k).events.length + (account u k).value.1.credit) := by
  rw [credit_eq h,next_credit h s k]
  exact loss_eq q h.1 (age_lt h) s k

theorem clips_iff (h : Tracks c u) (s : Workspace X) (k : Command X) :
    (step q c s k).events.length + (account u k).value.1.credit < u.credit ↔
      expires q c.edits k := by
  rw [← loss_pos,shortfall h s k]
  omega

theorem split_step (h : Tracks c u) (s : Workspace X) (k : Command X) :
    (step q c s k).events.length + loss q c.edits k + (account u k).value.1.credit =
      (account u k).cost + u.credit := by
  rw [shortfall h s k,(step_balance h s k).2.2]
  omega

theorem settles_step (h : Tracks c u) (s : Workspace X) (k : Command X) :
    Credit.settled u.credit (account u k).value.1.credit (account u k).cost =
      (step q c s k).events.length + loss q c.edits k := by
  rw [Credit.settled,← split_step h s k,Nat.add_sub_cancel]

theorem zero_on_reset (h : Tracks c u) (s : Workspace X)
    (k : Command X) (e : expires q c.edits k) :
    (account u k).cost = 0 ∧ (account u k).value.1.credit = 0 ∧
    (step q c s k).events.length < u.credit := by
  have v := (clips_iff h s k).mpr e
  have r := e.2.1
  have x : (account u k).value.1.credit = 0 := by
    rw [next_credit h s k,advance,if_pos e.1,if_neg (by omega : ¬ c.edits+1 < q.interval)]
    exact Nat.mul_zero _
  rw [(step_balance h s k).2.2]
  omega

theorem exact_off_reset (h : Tracks c u) (s : Workspace X)
    (k : Command X) (e : ¬ expires q c.edits k) :
    Credit.settled u.credit (account u k).value.1.credit (account u k).cost =
      (step q c s k).events.length := by
  have j := mt (loss_pos q c.edits k).mp e
  rw [settles_step h s k,Nat.eq_zero_of_not_pos j,Nat.add_zero]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
