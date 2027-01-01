import FastLDMI.Audit.Epoch.Search

/-! The last rerun provides the physical table used for readback.
The table list and its cost are the ones billed by `Numeric.rounds`. -/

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


variable {d : Result (Decision (Fin N) D)} {r : Result (List (Table N K))}

def DecisionRun (U : Service N V B K) (ax : Axis (Fin N))
    (net : Network A c (plain (Fin N) P)) (batch lim budget : ℕ) (xs : List P)
    (d : Result (Decision (Fin N) D)) (r : Result (List (Table N K))) :=
  let n := lengthRun xs
  ∃ q t u h, Search U ax net batch lim budget xs (n.value+1) 0 (n.value+1) q t ∧
    Trial U ax net batch lim budget xs q.value.position u h ∧
    d = ⟨⟨q.value.position,u.value.answer,u.value.cache,u.value.ledger::q.value.record⟩,
      searchSetup+n.cost+q.cost+u.cost⟩ ∧ r = retain h t

theorem DecisionRun.erase (h : DecisionRun U ax net batch lim budget xs d r) :
    d = decidePrefix ax c batch lim budget xs ∧ r = rounds U d.value ∧
    ∃ m ms, r.value = m::ms ∧ stores A m d.value.cache := by
  obtain ⟨q,t,u,i,p,v,rfl,rfl⟩ := h
  refine ⟨?_,?_,_,_,rfl,v.erase.2.2⟩
  · simp only [decidePrefix,←p.erase.1,←v.erase.1]
  simp only [rounds,walk,retain,v.erase.2.1,p.erase.2]

theorem decide (ok : U.Valid n) (val : U.value = A)
    (ready : Prepared ∅ net o.init (blank o.stack)) (ax : Axis (Fin N))
    (batch lim budget : ℕ) (xs : List P) :
    let d := decidePrefix ax c batch lim budget xs
    DecisionRun U ax net batch lim budget xs d (rounds U d.value) := by
  let v := (lengthRun xs).value+1
  let q := locateRun ax c batch lim budget xs v 0 v
  refine ⟨_,_,_,_,search ok val ready ax batch lim budget xs v 0 v,
    trial ok val ready ax batch lim budget xs q.value.position,rfl,?_⟩
  simp only [decidePrefix,rounds,walk,q,v,retain]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
