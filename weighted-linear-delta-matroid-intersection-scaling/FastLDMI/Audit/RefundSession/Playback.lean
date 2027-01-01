import FastLDMI.Audit.RefundSession.Replay
import FastLDMI.Audit.RefundSession.Opening
import FastLDMI.Audit.RefundSession.Cost

/-! # Accounts of the final replay, including the walk gathering the reports -/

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


def logResult (r : Rig I K D α) (m : Inbox I K) (l : Sheet (r.tower m)) :
    Result r.Reports :=
  ⟨r.collect m l,r.fee m l⟩

def finalTape (s : Workspace X) (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (D : Type) (m : Inbox I K) (l : Sheet ((wheels A g D).tower m)) : Account X :=
  let r := wheels A g D
  let obs := viewer A μ g D s
  let f := traceLog rq m r obs l
  let y := readReports A g D (logResult r m l).value
  (collect r obs f).offset (warmCost g + y.cost)

variable {m : Inbox I K} {win : Bool} {bill : Spool.Bill I}
    {l : Sheet ((wheels A g D).tower m)}

theorem finalTape_ok (s : Workspace X)
    (h : Scalar.Causal ((wheels A g D).tower m) (warmup A μ g D).value xs win bill l) :
    Tallies rq (finalTape s A μ g D m l)
      ((warmup A μ g D).cost+(gather A g D (logResult (wheels A g D) m l)).cost)
      (2*hs.length) := by
  constructor
  · intro j
    have t := traceLog_clock (viewer A μ g D s) h (viewer_ready A μ g D s) j
    have u := warmed A μ g D s
    simp only [finalTape,Account.offset_clock,gather,logResult]
    rw [t]
    omega
  simp only [finalTape,Account.offset_count,size,viewer_count]

/-- Use precisely the causal history consumed by the final replay. -/
def Playback (s : Workspace X) (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (m : Inbox I K) (xs : List (Bid D I K)) (win : Bool)
    (y : Result (Compact I X K)) (t : Account X) :=
  ∃ bill l, Scalar.Causal ((wheels A g D).tower m) (warmup A μ g D).value xs win bill l ∧
    y = gather A g D (logResult (wheels A g D) m l) ∧ t = finalTape s A μ g D m l

variable {s : Workspace X} {y z : Result (Compact I X K)} {t u : Account X}

theorem Playback.recall (h : Playback s A μ g m xs win y t) : Recall A μ g m xs win y := by
  obtain ⟨_,_,c,rfl,_⟩ := h
  exact ⟨_,⟨_,_,c,rfl⟩,rfl⟩

theorem Playback.of_recall (s : Workspace X) (h : Recall A μ g m xs win y) :
    ∃ t, Playback s A μ g m xs win y t := by
  obtain ⟨_,⟨_,_,c,rfl⟩,rfl⟩ := h
  exact ⟨_,_,_,c,rfl,rfl⟩

theorem Playback.unique (h : Playback s A μ g m xs win y t) (k : Playback s A μ g m xs win z u) :
    t = u := by
  obtain ⟨_,_,a,_,rfl⟩ := h
  obtain ⟨_,_,b,_,rfl⟩ := k
  rw [(a.unique b (.id ..)).2.2]

theorem Playback.tally (h : Playback s A μ g m xs win y t) :
    Tallies rq t ((warmup A μ g D).cost + y.cost) (2*hs.length) := by
  obtain ⟨_,_,c,rfl,rfl⟩ := h
  exact finalTape_ok s c

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
