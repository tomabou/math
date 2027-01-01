import FastLDMI.Audit.RefundSession.Final

/-! # Public exact settlement for one full session, with no hypotheses on the backend -/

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
variable {I K D P Q : Type} [LinearOrder I] [Field K] [Fintype X]
  {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
  {r : Rig I K D α} {child : Rig I K D β} {tag : Receipt I K D β.Wire}
variable [Fintype I] [DecidableEq K] {w : Zone I X K} {rq : Room w.plan.slot}
  {L H : Finset I} {hs : List (Finset I)} {g : Pilot w rq hs}
  {A : I → I → K} {μ : List X} {p : Hardware.Backend I K D} {xs : List (Bid D I K)}
  {limit budget storage : ℕ}
open Station


variable {z : Artifact D I X K} {b : Result (List p.port.Table)}

/-- An instrumented session projects to the given session and conversely has unique
    dictionary traffic, for any contents of the work area. The observer never supplies
    a time or a test to the session. -/
theorem report (s : Workspace X) :
    Session A μ g p storage limit xs z b ↔
    ∃! t, Report s A μ g p storage limit xs z b t := by
  constructor
  · intro h
    obtain ⟨t,v⟩ := Report.of_session s h
    exact ⟨t,v,fun _ u => u.unique v⟩
  rintro ⟨_,h,_⟩
  exact h.session

/-- Exact separation of the CPU bill into ordinary work, the actual length of the
    dictionary executions and the portion forfeited at resets. The numeric callbacks
    still produce their original result and clock in the separate value `b`. -/
theorem complete (s : Workspace X) (h : Session A μ g p storage limit xs z b) :
    ∃! t, Report s A μ g p storage limit xs z b t ∧
      t.tables.length = 2*hs.length*(z.value.1.record.length+1) ∧
      ∀ j : Scratch X,
        t.other + (t.tables.flatMap fun f => f.events rq j).length + t.expired rq = z.cost ∧
        t.work rq j ≤ z.cost ∧
        (t.work rq j < z.cost ↔ 1 < rq.interval ∧ ∃ f ∈ t.tables, rq.interval ≤ writes f.calls) := by
  obtain ⟨t,r⟩ := Report.of_session s h
  refine ⟨t,⟨r,r.tally.count,r.tally.compute⟩,?_⟩
  exact fun _ v => v.1.unique r

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
