import FastLDMI.Audit.RefundSession.Chain

/-! # Every physical line of the last playback -/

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

def traceLog (q : Room d) (M : Station.Inbox I K) :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → Watch q r →
    Sheet (r.tower M) → Tapes X r
  | _,_,.finish,_,_ => offload
  | _,_,.layer _ _ b,w,l =>
    ((w.1.replay M l.1).join (.idle X prepareStage),traceLog q M b w.2 l.2)

variable {M : Station.Inbox I K} {x : r.State} {xs : List α.Wire}
    {win : Bool} {bill : Spool.Bill I} {l : Sheet (r.tower M)}

theorem traceLog_paid (w : Watch q r) (h : Scalar.Causal (r.tower M) x xs win bill l) :
    ∃ y, Paid r w (traceLog q M r w l) x y (r.fee M l) := by
  induction r generalizing bill with
  | finish => exact ⟨x,rfl⟩
  | layer dev tag child ih =>
    simp only [Rig.tower,Scalar.Causal] at h
    obtain ⟨ys,_,_,a,b,_⟩ := h
    obtain ⟨v,p⟩ := w.1.replay_paid (row:=l.1) a
    obtain ⟨z,k⟩ := ih w.2 b
    refine ⟨(v,z),?_⟩
    rw [Paid,traceLog,Rig.fee]
    exact ⟨_,_,p.join (Monitor.paid.idle ..),k,by omega⟩

theorem traceLog_clock (w : Watch q r) (h : Scalar.Causal (r.tower M) x xs win bill l)
    (k : ready r w x) (s : Scratch X) :
    (collect r w (traceLog q M r w l)).clock q s = startup r w + r.fee M l := by
  obtain ⟨_,f⟩ := traceLog_paid w h
  exact f.exact_clock k s

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund.Sessions
