import FastLDMI.Audit.Epoch.Collector
import FastLDMI.Audit.Epoch.Fit

/-! Descent through the actual seven controller layers of each slab.
The fifth log is passed to mark collection for precisely this slab. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

namespace ReplayMarks
variable {r : LocalData I K} {M : I → I → K} {ts : List (Tag I)}
    {u : w.stock = ∅} {xs : List (Mail X I K)}

theorem segment {tail : Assembly I (Mail X I K)}
    {c : Script X K D W tail.stack} {net : Network w.matrix c (received w.matrix X)}
    {e : w.size ≤ W} {s : (Scalar.segment w μ tail).State} {z : Tags (Scalar.segment w μ tail).stack}
    {log : Sheet (Scalar.segment w μ tail).stack}
    (h : Recorded C (networkSegment w e μ tail u net) s z xs ts log)
    (fit : Fitted r (scriptSegment w e μ tail c)) (paid : ∀ i ∈ C, M i = w.matrix i) :
    let t := stripLayer w μ tail log
    collectLoop r M w t.1.2 = Scalar.collectLoop w t.1.2 ∧ Fitted r c ∧
      ∃ ys tags, Recorded C net s.2.2.2.2.2.2.2 z.2.2.2.2.2.2.2 ys tags t.2 := by
  obtain ⟨_,_,_,a⟩ := h
  obtain ⟨_,_,_,b⟩ := a
  obtain ⟨_,_,_,d⟩ := b
  obtain ⟨_,_,_,f⟩ := d
  obtain ⟨_,_,k,j⟩ := f
  obtain ⟨_,_,_,l⟩ := j
  obtain ⟨ys,t,_,p⟩ := l
  exact ⟨collect_eq fit.1 paid k,fit.2.2.2.2.2.2.2.2.2.2.2.2.2.2,ys,t,p⟩

theorem line {s : (Scalar.line w μ L hs).State} {z : Tags (Scalar.line w μ L hs).stack}
    {log : Sheet (Scalar.line w μ L hs).stack}
    (h : Recorded C (networkLine (D:=D) w u μ L hs) s z xs ts log)
    (fit : Fitted r (scriptLine (D:=D) w μ L hs)) (paid : ∀ i ∈ C, M i = w.matrix i) :
    Data r M w L hs (stripLine w μ L hs log) := by
  induction hs generalizing L xs ts with
  | nil => exact .bottom
  | cons H hs ih =>
    rw [networkLine] at h
    obtain ⟨g,t,_,_,q⟩ := segment h fit paid
    rw [stripLine]
    exact .more (ih q t) g

theorem stack {bs : List (Bid D I K)} {s : (conveyor w μ hs D).State}
    {z : Tags (conveyor w μ hs D).stack} {log : Sheet (conveyor w μ hs D).stack}
    (h : Recorded C (wired w u μ hs D) s z bs ts log)
    (fit : Fitted r (stackCode w μ hs D)) (paid : ∀ i ∈ C, M i = w.matrix i) :
    Data r M w w.live hs (stripRun w μ hs log).value.2 := by
  rw [(stripRun_spec w μ hs log).1]
  obtain ⟨_,_,_,_,_,_,q⟩ := h
  exact line q fit.2.2.2.2 paid

end ReplayMarks

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
