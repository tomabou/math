import FastLDMI.Audit.Epoch.Begin
import FastLDMI.Audit.Epoch.Select

/-! Prefix selection with explicit paid reads. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}


open Numeric
open MM (Result)
variable {V B : Type} {N : ℕ}
    {U : Service N V B K} {M A : Table N K}
    {ax : Axis (Fin N)} {o : Assembly (Fin N) P} {c : Script X K D W o.stack}
    {net : Network A c (plain (Fin N) P)} {budget i hi lo : ℕ}
    {q : Result (ArrivalLog (Fin N) D o.State)} {H : Result (Table N K)}

variable {r : LocalData (Fin N) K} {d : Result (Decision (Fin N) D)}
    {m : Result (List (Table N K))}

def onlinePrefix (r : LocalData (Fin N) K) (U : Service N V B K) (ax : Axis (Fin N))
    (c : Script X K D W o.stack) (batch lim budget : ℕ) (xs : List P) :=
  let n := lengthRun xs
  let q := bisect r U ax c batch lim budget xs (n.value+1) 0 (n.value+1)
  let u := beginTrial r U ax c batch lim budget xs q.1.value.position
  (Result.mk (Decision.mk q.1.value.position u.1.value.answer u.1.value.cache
     (u.1.value.ledger::q.1.value.record)) (searchSetup+n.cost+q.1.cost+u.1.cost),
     retain u.2 q.2)

theorem DecisionRun.execute (h : DecisionRun U ax net batch lim budget xs d m)
    (fit : Fitted r c) : onlinePrefix r U ax c batch lim budget xs = (d,m) := by
  obtain ⟨q,t,u,i,p,v,rfl,rfl⟩ := h
  simp only [onlinePrefix,p.execute fit,v.execute fit]

variable {w : Zone (Fin N) X K} {hs : List (Finset (Fin N))}
    {u : w.stock = ∅} {bs : List (Bid D (Fin N) K)}

def online (r : LocalData (Fin N) K) (U : Service N V B K)
    (w : Zone (Fin N) X K) (μ : List X) (hs : List (Finset (Fin N)))
    (cap batch lim : ℕ) (bs : List (Bid D (Fin N) K)) :=
  let n := lengthRun hs
  let fuel := publicBudget cap n.value batch lim
  let z := onlinePrefix (o:=conveyor w μ hs D) r U w.dia (stackCode w μ hs D) batch lim fuel bs
  (Result.mk z.1.value (indexBudgetTime+n.cost+z.1.cost),z.2)

theorem Choice.execute (v : Choice U w u μ hs cap batch lim bs d m)
    (fit : Fitted r (stackCode w μ hs D)) :
    online r U w μ hs cap batch lim bs = (d,m) := by
  obtain ⟨q,h,rfl⟩ := v
  simp only [online,h.execute fit]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
