import FastLDMI.Audit.Epoch.Run

/-! At each restart the physical table and the mask are both empty.
The table is filled only by the requests of this trial. -/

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

def Trial (U : Service N V B K) (ax : Axis (Fin N))
    (net : Network A c (plain (Fin N) P)) (batch lim budget : ℕ) (xs : List P) (i : ℕ)
    (q : Result (ArrivalLog (Fin N) D o.State)) (H : Result (Table N K)) :=
  let f := invoke (freshCache K ax) ()
  let u := copyBefore i xs
  let init := Numeric.prepare K N
  ∃ r y t, Synchronized A U batch lim net (guard lim o.clock budget)
      o.init (blank o.stack) u.value (u.value.map (fun _ => localTag (Fin N)))
      f.value init.value r y t ∧
    q = ⟨r.value,preparation+f.cost+u.cost+r.cost⟩ ∧
    H = ⟨t.value,callWith 1+init.cost+callWith 3+t.cost+produce 1⟩ ∧
    stores A t.value r.value.cache

theorem Trial.erase (h : Trial U ax net batch lim budget xs i q H) :
    q = restart ax c batch lim budget xs i ∧ H = Numeric.execution U q.value.ledger ∧
    stores A H.value q.value.cache := by
  obtain ⟨r,y,t,a,rfl,rfl,g⟩ := h
  exact ⟨by simp only [restart,←a.erase.1],by simp only [Numeric.execution,a.erase.2],g⟩

theorem trial (ok : U.Valid n) (val : U.value = A)
    (ready : Prepared ∅ net o.init (blank o.stack)) (ax : Axis (Fin N))
    (batch lim budget : ℕ) (xs : List P) (i : ℕ) :
    let q := restart ax c batch lim budget xs i
    Trial U ax net batch lim budget xs i q (Numeric.execution U q.value.ledger) := by
  have p : stores A (Numeric.prepare K N).value (invoke (freshCache K ax) ()).value := by
    simp only [invoke_value]
    simp [stores]
  have u : Prepared (invoke (freshCache K ax) ()).value net o.init (blank o.stack) := by
    rw [invoke_value];exact ready
  obtain ⟨r,y,t,a,_,g,_⟩ := synchronize ok val batch lim (guard lim o.clock budget) u p
    (plain_batch _ (copyBefore i xs).value)
  refine ⟨r,y,t,a,?_,?_,g⟩
  · simp only [restart,←a.erase.1]
  · simp only [restart,Numeric.execution,←a.erase.1,a.erase.2]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
