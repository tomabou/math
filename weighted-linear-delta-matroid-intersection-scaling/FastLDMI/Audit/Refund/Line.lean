import FastLDMI.Audit.Refund.Payment
import FastLDMI.Blocking.Pipe.Tier.LitePressLaws

/-! # Recovering requests made by a line of final playback -/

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

def event (M : Station.Inbox I K) :
    StageEvent I α.Wire β.Wire dev.State → Batch X
  | .receive x z =>
    (o.poll M x).join ((o.take M x z).join
      (.idle X (dispatchTime+dispatchTime+inputThen+Flow.watchPrice)))
  | .send x p =>
    (o.poll M x).join (.idle X (dispatchTime+outputThen+
      (if p.message.isSome then returnArgs 1 else pass1)+Flow.watchPrice))

def tail (M : Station.Inbox I K) : Option dev.State → Batch X
  | none => .idle X 0
  | some x => (o.poll M x).join (.idle X (dispatchTime + finalWait))

def line (M : Station.Inbox I K)
    (events : List (StageEvent I α.Wire β.Wire dev.State)) (last : Option dev.State) : Batch X :=
  events.foldr (fun a b => (o.event M a).join b) (o.tail M last)

theorem request (h : dev.driver M s = .need g) :
    (dev.poll M s).value.1 = none ∧ ∀ z, (dev.take M s z).value.1 = g z := by
  unfold Chip.driver materialize at h
  split at h
  · contradiction
  cases h
  exact ⟨by assumption,fun _ => rfl⟩

theorem announce (h : dev.driver M s = .give e t) :
    (dev.poll M s).value.1 = some (e,t) := by
  unfold Chip.driver materialize at h
  split at h
  · cases h
    assumption
  contradiction

theorem line_wait (h : dev.driver M s = .need g) :
    (o.tail M (some s)).Paid (o.names s) (o.names s) (dev.lastFee M (some s)) := by
  have p := (request h).1
  have fee : dev.pollFee M s = (dev.poll M s).cost+dispatchTime := by
    dsimp only [Chip.pollFee]
    rw [p]
  rw [Chip.lastFee,fee,tail]
  exact ((o.waiting p).neutral.extend _).move (by omega)

theorem line_read (h : dev.driver M s = .need g) (z : α.Wire) :
    (o.event M (.receive s z)).Paid (o.names s) (o.names (g z))
      (dev.eventFee M (.receive s z)) := by
  obtain ⟨p,hz⟩ := request h
  rw [← hz z]
  have fee : dev.pollFee M s = (dev.poll M s).cost+dispatchTime := by
    dsimp only [Chip.pollFee]
    rw [p]
  simp only [event,Chip.eventFee,fee,o.cash]
  exact ((o.waiting p).neutral.join ((o.taken M s z).pay.extend _)).move (by omega)

theorem line_send (h : dev.driver M s = .give e t) :
    (o.event M (.send s e)).Paid (o.names s) (o.names t)
      (dev.eventFee M (.send s e)) := by
  have p := announce h
  have fee : dev.pollFee M s = Credit.settled (dev.bank s) (dev.bank t) (dev.poll M s).cost + dispatchTime := by
    dsimp only [Chip.pollFee]
    rw [p]
  simp only [event,Chip.eventFee,fee,o.cash]
  exact ((o.sending p).pay.extend _).move (by omega)

end Observe

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
