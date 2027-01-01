import FastLDMI.Audit.RefundSession.Warm

/-! # Every activation and all work around it in a new probe -/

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

def openCost (w : Zone I X K) {q : Room w.plan.slot} :
    {L : Finset I} → {hs : List (Finset I)} → TrackList w q L hs → ℕ
  | _,_,.last _ _ =>
    let d := enumerate w.plan.row w.sources
    test1 + callWith 2 + d.cost + formNode 4 + produce 2
  | L,H::_,.next _ v =>
    let m := use ((w.atLive L).slab H) 0
    let o := enumerate w.plan.row H
    overhead m + callWith 2 + o.cost + callWith 4 + openCost w v + localOps 8 1 20

def warmCost (g : Pilot w rq hs) :=
  callWith 3 + openCost w g.body + localOps 6 1 10

theorem opened (A : I → I → K) (μ : List X) (D : Type) (s : Workspace X)
    (v : TrackList w rq L hs) :
    startup (trackWires w A D v) (trackWatch w A μ D s v) + openCost w v =
      (wake w A μ D v).cost := by
  induction v with
  | last => exact Nat.zero_add _
  | next b v ih =>
    have e := install b A μ s (trackWires w A D v) (trackWatch w A μ D s v)
    simp only [trackWires,trackWatch,openCost,wake]
    omega

theorem warmed (A : I → I → K) (μ : List X) (g : Pilot w rq hs)
    (D : Type) (s : Workspace X) :
    startup (wheels A g D) (viewer A μ g D s) + warmCost g = (warmup A μ g D).cost := by
  have t := opened A μ D s g.body
  change 0+(0+startup (trackWires w A D g.body) (trackWatch w A μ D s g.body))+
    warmCost g = _
  simp only [warmCost,warmup]
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
