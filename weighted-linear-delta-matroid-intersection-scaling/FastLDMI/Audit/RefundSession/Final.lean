import FastLDMI.Audit.RefundSession.Playback
import FastLDMI.Audit.RefundSession.Decision
import FastLDMI.Blocking.Pipe.Tier.LiteSession

/-! # One account of all dictionary instances in the actual session -/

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


/-- A session with the original callbacks and outcome. Records are obtained from the
    actual warmups, polls and iterations. There is no equality involving the price in
    the definition of a valid account. -/
def Report (s : Workspace X) (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (p : Hardware.Backend I K D) (storage limit : ℕ) (xs : List (Bid D I K))
    (z : Artifact D I X K) (b : Result (List p.port.Table)) (t : Account X) :=
  let v := choosePrefix A μ g p storage limit xs
  let u := v.1
  let a := copyBefore u.value.1.position xs
  ∃ y f, Playback s A μ g u.value.2 a.value u.value.1.answer y f ∧
    z = sealResult A μ g xs u y ∧ b = v.2 ∧
    t = ((probes s A μ g p storage limit xs).add f).offset (a.cost+receiptCost)

variable {s : Workspace X} {z z' : Artifact D I X K} {b b' : Result (List p.port.Table)}
    {t u : Account X}

theorem Report.session (h : Report s A μ g p storage limit xs z b t) :
    Session A μ g p storage limit xs z b := by
  obtain ⟨_,_,r,e,c,_⟩ := h
  exact ⟨⟨_,r.recall,e⟩,c⟩

theorem Report.of_session (s : Workspace X) (h : Session A μ g p storage limit xs z b) :
    ∃ t, Report s A μ g p storage limit xs z b t := by
  obtain ⟨⟨y,a,k⟩,e⟩ := h
  obtain ⟨f,r⟩ := Playback.of_recall s a
  exact ⟨_,y,f,r,k,e,rfl⟩

theorem Report.unique (h : Report s A μ g p storage limit xs z b t)
    (k : Report s A μ g p storage limit xs z' b' u) : t = u := by
  obtain ⟨_,_,a,_,_,rfl⟩ := h
  obtain ⟨_,_,c,_,_,rfl⟩ := k
  rw [a.unique c]

theorem Report.tally (h : Report s A μ g p storage limit xs z b t) :
    Tallies rq t z.cost (2*hs.length*(z.value.1.record.length+1)) := by
  obtain ⟨y,f,a,rfl,_,rfl⟩ := h
  let v := choosePrefix A μ g p storage limit xs
  let u := v.1
  let e := (copyBefore u.value.1.position xs).cost
  have j := probes_ok s A μ g p storage limit xs
  refine ((j.add a.tally).offset (e+receiptCost)).move ?_ ?_
  · simp only [sealResult,e,u,v]
    omega
  exact (Nat.mul_succ _ _).symm

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
