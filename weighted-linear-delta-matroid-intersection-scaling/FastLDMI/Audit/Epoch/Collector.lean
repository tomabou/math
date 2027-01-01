import FastLDMI.Audit.Epoch.Mark

/-! The same retained table suffices for all mark collection calls.
The list equality preserves the exact cost. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

namespace ReplayMarks
variable {r : LocalData I K} {M : I → I → K} {events : List (DeskEvent I X K)}
  {z : Tag I} {s : Physical I X K} {ts ys : List (Tag I)}
  {xs : List (Shipment I X K)} {sent : List (Mail X I K)} {last : Option (Physical I X K)}

theorem emitted (fit : Local r w) (m : ∀ i ∈ C, M i = w.matrix i)
    {s : Physical I X K} {e : Pulse I (Mail X I K)} (g : Granted w C C s)
    (u : collectLoop r M w events = Scalar.collectLoop w events) :
    collectLoop r M w (.send s e::events) = Scalar.collectLoop w (.send s e::events) := by
  rw [collectLoop,Scalar.collectLoop,u,mark_value fit m g]

theorem received_eq (r : LocalData I K) (M : I → I → K) (w : Zone I X K)
    (s : Physical I X K) (x : Shipment I X K) :
    markRun r M w (.receive s x) = Scalar.markRun w (.receive s x) := by
  simp only [markRun,Scalar.markRun]
  cases s.1.2 <;> cases x.1 <;> rfl

theorem collect_eq (fit : Local r w) (m : ∀ i ∈ C, M i = w.matrix i)
    (t : OnLog (creditRule w) C s z xs ts sent ys events last) :
    collectLoop r M w events = Scalar.collectLoop w events := by
  induction t with
  | wait => rfl
  | take _ _ _ _ ih =>
    rw [collectLoop,Scalar.collectLoop,ih,received_eq]
  | give a _ _ _ ih => exact emitted fit m a ih
  | hit a _ _ _ => exact emitted fit m a rfl

inductive Data (r : LocalData I K) (M : I → I → K) (w : Zone I X K) :
    Finset I → List (Finset I) → Dossier I X K → Prop
  | bottom {L es} : Data r M w L [] ⟨[],es⟩
  | more {L H hs d a} :
      Data r M w (L \ H) hs d →
      collectLoop r M ((w.atLive L).slab H) a.2 =
        Scalar.collectLoop ((w.atLive L).slab H) a.2 →
      Data r M w L (H::hs) (d.add a)

end ReplayMarks

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
