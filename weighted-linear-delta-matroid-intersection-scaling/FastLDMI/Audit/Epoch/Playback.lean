import FastLDMI.Audit.Epoch.RenderExact
import FastLDMI.Audit.Epoch.Recorded

/-! Physical event production for the final synchronous replay.
Reconstruct the controller from its two measured entry points, with
all numerical reads directed at the retained table or local factors. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {r : LocalData I K} {M : I → I → K}
    {a : Signal I P} {b : Signal I Q} {f : Rule k a b}
    {z : Tag I} {xs' ys' : List (Tag I)} {ys : List Q} {win : Bool}
    {j : Spool.Bill I} {last : Option R} {events : List (StageEvent I P Q R)}

def actual (r : LocalData I K) (M : I → I → K) (k : Controller w p) : Driver I P Q R :=
  materialize (fun a => (load r M k a.1 a.2).value) (fun s => (poll r M k s).value)

theorem actual_at (v : Local r w) (empty : w.stock = ∅)
    (h : ∀ i ∈ C, M i = w.matrix i)
    (u : Permit C C k s) : actual r M k s = p s := by
  have b : actual r M k s = k.driver s := by
    simp only [actual,Controller.driver,materialize,load_eq v empty,poll_eq v h u]
  rw [b,k.driver_eq]

def meter (r : LocalData I K) (M : I → I → K) (k : Controller w p) :
    StageEvent I P Q R → ℕ
  | .receive s x => (poll r M k s).cost + (load r M k s x).cost + inputThen
  | .send s e => (poll r M k s).cost + outputThen +
      (if e.message.isSome then returnArgs 1 else pass1)

def finish (r : LocalData I K) (M : I → I → K) (k : Controller w p) : Option R → ℕ
  | none => 0
  | some s => (poll r M k s).cost + finalWait

def replayLine (r : LocalData I K) (M : I → I → K) (k : Controller w p)
    (log : List (StageEvent I P Q R) × Option R) :=
  (log.1.map (meter r M k)).sum + finish r M k log.2

theorem OnLog.metered (v : Local r w) (empty : w.stock = ∅)
    (h : ∀ i ∈ C, M i = w.matrix i)
    (a : OnLog f C s z xs xs' ys ys' events last) :
    replayLine r M k (events,last) = linePrice k (events,last) := by
  induction a with
  | wait u _ => simp only [replayLine,linePrice,finish,closePrice,List.map_nil,poll_eq v h u]
  | take u _ _ _ ih | give u _ _ _ ih =>
    simp only [replayLine,linePrice,List.map_cons,List.sum_cons,meter,eventPrice,
      load_eq v empty,poll_eq v h u,Nat.add_assoc] at ih ⊢
    rw [ih]
  | hit u _ _ _ =>
    simp only [replayLine,linePrice,finish,closePrice,List.map_cons,List.sum_cons,
      List.map_nil,meter,eventPrice,poll_eq v h u]

theorem OnLog.actual (v : Local r w) (empty : w.stock = ∅)
    (h : ∀ i ∈ C, M i = w.matrix i)
    (a : OnLog f C s z xs xs' ys ys' events last) :
    ∃ j, Log (EpochAudit.actual r M k) s xs ys last.isNone j events last := by
  induction a with
  | wait u t => exact ⟨_,.wait ((actual_at v empty h u).trans t)⟩
  | take u t _ _ ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,.receive ((actual_at v empty h u).trans t) g⟩
  | give u t _ _ ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,.send ((actual_at v empty h u).trans t) g⟩
  | hit u t e _ => exact ⟨_,.hit ((actual_at v empty h u).trans t) e⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
