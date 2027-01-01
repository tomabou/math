import FastLDMI.Audit.Refund.Line

/-! # Settling a complete log, even if the last request is a hit -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}
open Finset LDMI Micro Arms.Dag Spool
open Flow Hardware

variable {I K D P Q : Type} [LinearOrder I] [Field K]
    [Fintype X] {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {w : Zone I X K} {rq : Room w.plan.slot}


namespace Observe

variable (o : Observe q dev)
    {M : Station.Inbox I K} {s t : dev.State} {e : Pulse I β.Wire} {g : α.Wire → dev.State}
    {xs : List α.Wire} {ys : List β.Wire} {win : Bool} {bill : Spool.Bill I}
    {events : List (StageEvent I α.Wire β.Wire dev.State)} {last : Option dev.State}

theorem line_paid (h : Log (dev.driver M) s xs ys win bill events last) :
    ∃ t, (∀ z, last = some z → t = z) ∧
      (o.line M events last).Paid (o.names s) (o.names t)
        (dev.lineFee M (events,last)) := by
  induction h with
  | @wait s g p =>
    refine ⟨s,fun _ e => Option.some.inj e,?_⟩
    simpa only [Chip.lineFee,List.map_nil,List.sum_nil,Nat.zero_add,line,List.foldr_nil]
      using (o.line_wait p)
  | @receive s g x xs ys win a events last p _ ih =>
    obtain ⟨t,z,k⟩ := ih
    refine ⟨t,z,?_⟩
    simp only [Chip.lineFee,List.map_cons,List.sum_cons,Nat.add_assoc]
    exact (o.line_read p x).join k
  | send p _ ih =>
    obtain ⟨t,z,k⟩ := ih
    refine ⟨t,z,?_⟩
    simp only [Chip.lineFee,List.map_cons,List.sum_cons,Nat.add_assoc]
    exact (o.line_send p).join k
  | @hit s e t y p _ =>
    refine ⟨t,fun _ h => (nomatch h),?_⟩
    simp only [Chip.lineFee,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact (o.line_send p).join (Batch.billed_idle _ 0).neutral

theorem replay (h : Log (dev.driver M) s xs ys win bill events last)
    (p : Tracks c (o.names s)) :
    let f := o.line M events last
    let a := history q c f.calls
    let n := dev.lineFee M (events,last)
    ∃ t, (∀ z, last = some z → t = z) ∧
      Tracks a.value.1 (o.names t) ∧
      a.value.2 = (bills (o.names s) f.calls).2.1 ∧
      f.other + a.events.length + f.waste q c = n ∧
      (f.other + a.events.length < n ↔
        1 < q.interval ∧ q.interval ≤ c.edits + writes f.calls) := by
  obtain ⟨v,z,b⟩ := o.line_paid h
  exact ⟨v,z,b.total p⟩

end Observe

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
