import FastLDMI.Audit.Refund.Cost

/-! # The credit is a function of the stored counter -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}

/-- Project the stored counter, without stepping through names or reading a clock. -/
def advance (q : Room d) (a : ℕ) (k : Command X) :=
  if changes k then if a+1 < q.interval then a+1 else 0 else a

def balance (q : Room d) (a : ℕ) := 200 * q.term * a

theorem counter (q : Room d) (c : Current X) (s : Workspace X) (k : Command X) :
    (step q c s k).value.1.edits = advance q c.edits k := by
  cases k with
  | add | fuse =>
    simp only [step,after,renew,advance,changes,if_true]
    split <;> rfl
  | find => rfl

theorem credit_eq (h : Tracks c u) : u.credit = balance q c.edits := by
  have e := h.1.trans (congrArg Directory.age h.2)
  rw [e]
  rfl

theorem age_lt (h : Tracks c u) : c.edits < q.interval := by
  rw [h.1.trans (congrArg Directory.age h.2)]
  exact u.good.young

variable [Fintype X]

theorem next_credit (h : Tracks c u) (s : Workspace X) (k : Command X) :
    (account u k).value.1.credit = balance q (advance q c.edits k) := by
  rw [credit_eq (step_balance h s k).1,counter]

/-- The next balance only needs the command and the previous counter. -/
theorem budget (h : Tracks c u) (s : Workspace X) (k : Command X) :
    (account u k).cost = (step q c s k).events.length +
      balance q (advance q c.edits k) - balance q c.edits := by
  rw [(step_balance h s k).2.2,next_credit h s k,credit_eq h]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
