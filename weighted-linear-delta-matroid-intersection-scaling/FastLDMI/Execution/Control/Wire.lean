import FastLDMI.Execution.Control.Offer
import FastLDMI.Blocking.Pipe.Tier.LiteWheels

/-! Transfer to the first two controllers in the installed hardware. Their physical polls preserve the original return values, state, recorder flags and charges. -/

namespace FastLDMI.Steps.Arithmetic
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Spool
variable {I X K D : Type} [LinearOrder I] [Fintype I] [LinearOrder X] [Fintype X]
  [Field K] [DecidableEq K] {d : Arms.Dag.Order X} {q : Room d}

namespace Trigger
open Hardware

def deliver {P Q R T U : Type} (f : Q → T) (a : Recorder I P Q U)
    (z : MM.Result (Output I Q R)) : MM.Result (Output I T R × List U) :=
  let l := match z.value with
    | none => []
    | some (e,_) => (a.send e).toList
  ⟨(relayOut f id z.value,l),z.cost⟩

variable {w : Scalar.Zone I X K} {rq : Room w.plan.slot} {hs : List (Finset I)}

theorem send_wire (g : Pilot w rq hs) (m : Station.Inbox I K) (b : Bid D I K) :
    (Hardware.direct (K:=K) (bidsMeter D g.base w.plan.row) (silent ..)).poll m (some b) =
      deliver id (silent I (Bid D I K) (Bid D I K)) (send g.base (issue g.base w.plan.row b)) := by
  rw [issue_exact];rfl

theorem receive_wire (g : Pilot w rq hs) (m : Station.Inbox I K)
    (s : Marked D I K) (z : File D I K) :
    (Hardware.opening w.matrix (startBids g.base w g.live D)).take m s (expose g.base z) =
      ⟨((s.1,some (expose g.base z)),[]),localOps 2 0 4⟩ := rfl

theorem open_wire (g : Pilot w rq hs) (m : Station.Inbox I K) (n : ℕ) (b : Bid D I K) :
    let z := issue g.base w.plan.row b
    (Hardware.opening w.matrix (startBids g.base w g.live D)).poll m
      (n,some (expose g.base z.value)) =
      deliver (fun u => carrying u none) (flags I (Bid D I K) (Mail X I K))
        (poll g.base w n z.value) := by
  dsimp only
  rw [poll_exact _ _ g.live];rfl

theorem trial (g : Pilot w rq hs) (n : ℕ) (b : Bid D I K) :
    (poll g.base w n (issue g.base w.plan.row b).value).value =
      report (openPair w.plan.row w.live w.stamp) (n,some b) := by
  rw [poll_exact _ _ g.live,issued]
  exact offer_value g.base w g.live _

end Trigger

end FastLDMI.Steps.Arithmetic
