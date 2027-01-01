import FastLDMI.Audit.Refund.Flat
import FastLDMI.Audit.Refund.Pop
import FastLDMI.Audit.Refund.Reads
import FastLDMI.Audit.Refund.Fork
import FastLDMI.Audit.Refund.Bottom

/-! # All branches of residentRender on its physical inbox -/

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

variable {I K D P Q : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    [Fintype X] {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {w : Zone I X K} {rq : Room w.plan.slot}

open Station
set_option maxRecDepth 2400
set_option synthInstance.maxSize 2200
set_option linter.unusedSectionVars false

namespace Lock
variable (s : Workspace X)

def render (b : Stage w rq) (D : I → I → K) (m : Inbox I K) (u : Locker rq I K)
    (cold : X → Option I) (ps : List (Option I)) : Gear I X K → Batch X
  | .start p => start s w.plan p
  | .branch p k =>
    branchEvent s (w:=use w (cacheImage b.area m)) (rq:=rq)
      (readAt b (cacheImage b.area m)) u p.color k p.scene
  | .bottom p => baseEvent s b m u p cold
  | .flat _ x y => flatEvent s b m u cold x y
  | .walk _ _ e _ x _ => walking s (use w D) u ps e x
  | .pop _ _ e h => release s e h
  | .confirm p _ => confirmation s w.plan p
  | .back p tr U => ascent s (use w (cacheImage b.area m)) p U tr
  | _ => .idle X 0

theorem rendered (b : Stage w rq) (D : I → I → K) (m : Inbox I K) (u : Locker rq I K)
    (cold : X → Option I) (ps : List (Option I)) (g : Gear I X K)
    {r : Result (Parcel rq I K)} (h : residentRender b D m u cold ps g = some r) :
    Posts (render s b D m u cold ps g) u r := by
  cases g <;> simp only [residentRender] at h <;> cases h
  · exact select_start ..
  · exact branch s (w:=use w (cacheImage b.area m)) (rq:=rq) (readAt b (cacheImage b.area m)) ..
  · exact bottom ..
  · exact flatEvent_ok ..
  · exact walk ..
  · exact pop ..
  · exact confirm ..
  exact ascend ..

theorem silent (b : Stage w rq) (D : I → I → K) (m : Inbox I K) (u : Locker rq I K)
    (cold : X → Option I) (ps : List (Option I)) (g : Gear I X K)
    (h : residentRender b D m u cold ps g = none) :
    render s b D m u cold ps g = .idle X 0 := by
  cases g <;> first | rfl | contradiction
end Lock

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
