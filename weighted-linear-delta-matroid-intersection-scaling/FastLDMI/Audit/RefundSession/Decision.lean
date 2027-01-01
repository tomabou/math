import FastLDMI.Audit.RefundSession.Binary
import FastLDMI.Audit.RefundSession.Probe

/-! # All prefix probes including the extra call that retains the inbox -/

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

def probes (s : Workspace X) (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (p : Hardware.Backend I K D) (storage limit : ℕ) (xs : List (Bid D I K)) : Account X :=
  let n := lengthRun hs
  let fuel := Flow.reserve storage n.value rq.interval limit
  let r := Hardware.probe A μ g p limit fuel xs
  let t := trial s A μ g p limit fuel xs
  (lastTrial r t xs).offset (indexBudgetTime+n.cost+4*arith1)

theorem probes_ok (s : Workspace X) (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (p : Hardware.Backend I K D) (storage limit : ℕ) (xs : List (Bid D I K)) :
    let j := choosePrefix A μ g p storage limit xs
    Tallies rq (probes s A μ g p storage limit xs)
      j.1.cost (2*hs.length*j.1.value.1.record.length) := by
  let n := lengthRun hs
  let fuel := Flow.reserve storage n.value rq.interval limit
  have t := lastTrial_ok (trial_ok s A μ g p limit fuel xs) xs
  simp only [probes,choosePrefix]
  exact (t.offset (indexBudgetTime+n.cost+4*arith1)).move (by dsimp only [fuel,n];omega) rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
