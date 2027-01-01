import FastLDMI.Audit.RefundSession.Chain

/-! # Recover the traces of a checkpoint tour

The observer reads the same first delivery and child answer used by
Hardware.run. A restart forwards both returned states. The two
successive tapes of each chip, and no other pairs, are concatenated. -/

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

def traceRun (q : Room d) (port : Port I K D) (l cap : ℕ) :
    ℕ → {P : Type} → {α : Cable I P} → (r : Rig I K D α) →
    Watch q r → r.State → List α.Wire → Finset I → port.Table →
    Station.Inbox I K → Tapes X r
  | _,_,_,.finish,_,_,_,_,_,_ => destination
  | 0,_,_,.layer u k r,_,_,_,_,_,_ => idle X (.layer u k r) spent
  | n+1,_,_,.layer u k r,w,s,xs,C,y,m =>
    let a := runBurst l u k m cap C s.1 xs
    let t := port.serve a.value.request y m
    let b := run port l cap n r s.2 a.value.sent a.value.cache t.1.value t.2.value
    let f := w.1.burst l k m cap C s.1 xs
    let g := traceRun q port l cap n r w.2 s.2 a.value.sent a.value.cache t.1.value t.2.value
    if b.1.value.answer || !a.value.hard then
      (f.join (.idle X (drain+finishHere)),g)
    else
      let h := traceRun q port l cap n (.layer u k r) w
        (a.value.state,b.1.value.state) a.value.rest b.1.value.cache b.2.1.value b.2.2.value
      append (.layer u k r) (f.join (.idle X (drain+resumeHere)),g) h
termination_by structural fuel _ _ _ _ _ _ _ _ _ => fuel

theorem step_paid (w : Watch q (.layer dev tag child))
    (x : (Rig.layer dev tag child).State)
    {y : dev.State} {z : child.State} {f : Batch X} {g : Tapes X child}
    {n m : ℕ} (k : ℕ)
    (a : w.1.paid f x.1 y n) (b : Paid child w.2 g x.2 z m) :
    Paid (.layer dev tag child) w (f.join (.idle X (drain+k)),g)
      x (y,z) (drain+n+m+k) := by
  rw [Paid]
  exact ⟨n+(drain+k),m,a.join (Monitor.paid.idle ..),b,by omega⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
