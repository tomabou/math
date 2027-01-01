import FastLDMI.Audit.RefundSession.Wire

/-! # All table traces start from the actual warmup, each time -/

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

theorem stage_ready (b : Stage w rq) (A : I → I → K) (μ : List X) (s : Workspace X)
    (r : Rig I K D (arrival w.matrix X)) (z : Watch rq r) {x : r.State}
    (h : ready r z x) :
    ready (stageWires b A r) (stageWatch b A μ s r z)
      (none,(Sensor.start rq w.H w.plan.base K).value,none,none,
       (Station.start (use w 0) rq μ).value,none,none,x) :=
  ⟨trivial,rfl,trivial,trivial,rfl,trivial,trivial,h⟩

theorem track_ready (A : I → I → K) (μ : List X) (D : Type)
    (s : Workspace X) (v : TrackList w rq L hs) :
    ready (trackWires w A D v) (trackWatch w A μ D s v) (wake w A μ D v).value := by
  induction v with
  | last => exact ⟨trivial,trivial⟩
  | next b v ih => exact stage_ready b A μ s _ _ ih

theorem viewer_ready (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (D : Type) (s : Workspace X) :
    ready (wheels A g D) (viewer A μ g D s) (warmup A μ g D).value :=
  ⟨trivial,trivial,track_ready A μ D s g.body⟩

/-- Work other than the two startup procedures in installCost. -/
def overhead (w : Zone I X K) :=
  let clear := w.dex.len*(readNode 2+test1+8*fetch1+8*store1+pass1)
  let stock := w.dia.len*(test1+store1+arith1+pass1)
  localOps 24 4 48+5*callWith 4+clear+stock

theorem install (b : Stage w rq) (A : I → I → K) (μ : List X) (s : Workspace X)
    (r : Rig I K D (arrival w.matrix X)) (z : Watch rq r) :
    startup (stageWires b A r) (stageWatch b A μ s r z) + overhead (use w 0) =
      installCost (use w 0) rq μ + startup r z := by
  change (0+((Sensor.start rq w.H w.plan.base K).cost+
    (0+(0+((Station.start (use w 0) rq μ).cost+(0+(0+startup r z))))))) +
      overhead (use w 0) = (overhead (use w 0) +
        ((Sensor.start rq w.H w.plan.base K).cost+(Station.start (use w 0) rq μ).cost)) +
        startup r z
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
