import FastLDMI.Audit.RefundSession.Opening
import FastLDMI.Audit.RefundSession.Recorded
import FastLDMI.Audit.RefundSession.Cost

/-! # A whole trial with its fresh tables, copy and numeric callbacks -/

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

def trial (s : Workspace X) (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (p : Hardware.Backend I K D) (limit budget : ℕ) (xs : List (Bid D I K)) (i : ℕ) : Account X :=
  let t := invoke (freshCache K w.dia) ()
  let u := copyBefore i xs
  let z := warmup A μ g D
  let clear := w.dia.len*(test1+fetch1+store1+pass1)
  let f := guard limit (7*hs.length+3) budget
  let v := run p.port rq.interval limit f (wheels A g D) z.value u.value t.value
    p.seed.value (fun _ => none)
  let obs := viewer A μ g D s
  let stamp := traceRun rq p.port rq.interval limit f (wheels A g D) obs z.value
    u.value t.value p.seed.value (fun _ => none)
  let rest := preparation+t.cost+u.cost+clear+callWith 2+
    warmCost g+callWith 5+v.2.2.cost+localOps 12 2 9
  (collect (wheels A g D) obs stamp).offset rest

theorem trial_ok (s : Workspace X) (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (p : Hardware.Backend I K D) (limit budget : ℕ) (xs : List (Bid D I K)) (i : ℕ) :
    Tallies rq (trial s A μ g p limit budget xs i)
      (Hardware.probe A μ g p limit budget xs i).1.cost (2*hs.length) := by
  constructor
  · intro j
    have t := traceRun_clock rq p.port rq.interval limit
      (guard limit (7*hs.length+3) budget) (wheels A g D) (viewer A μ g D s)
      (warmup A μ g D).value (copyBefore i xs).value (invoke (freshCache K w.dia) ()).value
      p.seed.value (fun _ => none) (viewer_ready A μ g D s) j
    have u := warmed A μ g D s
    simp only [trial,Hardware.probe,Account.offset_clock]
    dsimp only at t
    rw [t]
    omega
  simp only [trial,Account.offset_count,size,viewer_count]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
