import FastLDMI.Audit.RefundSession.Stage

/-! # The two changing registries in each installed band -/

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

def stageWatch (b : Stage w rq) (A : I → I → K) (μ : List X) (s : Workspace X)
    (r : Rig I K D (arrival w.matrix X)) (z : Watch rq r) :
    Watch rq (stageWires b A r) :=
  (.fixed (fun _ => rfl),
   .live (sensor w rq A s) (sensorStart w rq A s),
   .fixed (fun _ => rfl),
   .fixed (fun _ => rfl),
   .live (desk b A s) (deskStart b A s μ),
   .fixed (fun _ => rfl),
   .fixed (fun _ => rfl),
   z)

def trackWatch (w : Zone I X K) {q : Room w.plan.slot} (A : I → I → K)
    (μ : List X) (D : Type) (s : Workspace X) :
    {L : Finset I} → {hs : List (Finset I)} → (v : TrackList w q L hs) →
    Watch q (trackWires w A D v)
  | _,_,.last _ _ => (.fixed (fun _ => rfl),())
  | _,_,.next b v => stageWatch b A μ s (trackWires w A D v) (trackWatch w A μ D s v)

def viewer (A : I → I → K) (μ : List X) (g : Pilot w rq hs) (D : Type) (s : Workspace X) :
    Watch rq (wheels A g D) :=
  (.fixed (fun _ => rfl),.fixed (fun _ => rfl),trackWatch w A μ D s g.body)

theorem stage_count (b : Stage w rq) (A : I → I → K) (μ : List X) (s : Workspace X)
    (r : Rig I K D (arrival w.matrix X)) (z : Watch rq r) :
    count (stageWires b A r) (stageWatch b A μ s r z) = 2 + count r z := by
  change 0+(1+(0+(0+(1+(0+(0+count r z)))))) = _
  omega

theorem track_count (A : I → I → K) (μ : List X) (D : Type) (s : Workspace X)
    (v : TrackList w rq L hs) :
    count (trackWires w A D v) (trackWatch w A μ D s v) = 2*hs.length := by
  induction v with
  | last => rfl
  | next b v ih =>
    refine (stage_count b A μ s (trackWires w A D v) (trackWatch w A μ D s v)).trans ?_
    rw [ih,List.length_cons]
    omega

theorem viewer_count (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (D : Type) (s : Workspace X) :
    count (wheels A g D) (viewer A μ g D s) = 2*hs.length := by
  change 0+(0+count (trackWires w A D g.body) (trackWatch w A μ D s g.body)) = _
  rw [track_count,Nat.zero_add,Nat.zero_add]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
