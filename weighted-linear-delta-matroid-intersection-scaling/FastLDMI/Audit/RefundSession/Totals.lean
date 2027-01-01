import FastLDMI.Audit.RefundSession.Ledger

/-! # Precisely when unused credit survives in the total -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
open LDMI Finset Control Micro Arms.Dag Spool Flow Hardware
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
set_option maxRecDepth 2800
set_option synthInstance.maxSize 2400

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

namespace Account

theorem expired_iff (p : Account X) (q : Room d) :
    0 < p.expired q ↔
      1 < q.interval ∧ ∃ t ∈ p.tables, q.interval ≤ writes t.calls := by
  have h (l : List (Lifetime X)) :
      0 < (l.map fun t => t.expired q).sum ↔
      1 < q.interval ∧ ∃ t ∈ l, q.interval ≤ writes t.calls := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have a := t.expired_zero q
      have y := q.positive
      have f : 0 < t.expired q ↔ 1 < q.interval ∧ q.interval ≤ writes t.calls := by omega
      have plus (m n : ℕ) : 0 < m+n ↔ 0 < m ∨ 0 < n := by omega
      rw [List.map_cons,List.sum_cons,plus,f,ih]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,and_or_left]
  exact h p.tables

theorem charged (p : Account X) (q : Room d) (s : Scratch X) :
    p.work q s ≤ p.clock q s ∧
    (p.work q s < p.clock q s ↔
      1 < q.interval ∧ ∃ t ∈ p.tables, q.interval ≤ writes t.calls) := by
  rw [← expired_iff]
  simp only [clock]
  omega

/-- Count the concatenation without any weights on the events. -/
theorem actual (p : Account X) (q : Room d) (s : Scratch X) :
    p.work q s = p.other + (p.tables.flatMap fun t => t.events q s).length := by
  unfold work
  induction p.tables with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    omega

end Account

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
