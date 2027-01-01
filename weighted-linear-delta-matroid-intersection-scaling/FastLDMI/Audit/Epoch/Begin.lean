import FastLDMI.Audit.Epoch.AdaptiveExact
import FastLDMI.Audit.Epoch.Search

/-! Explicit online trial and bisection. -/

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

variable {r : LocalData (Fin N) K}

def beginTrial (r : LocalData (Fin N) K) (U : Service N V B K) (ax : Axis (Fin N))
    (c : Script X K D W o.stack) (batch lim budget : ℕ) (xs : List P) (i : ℕ) :=
  let f := invoke (freshCache K ax) ()
  let u := copyBefore i xs
  let init := Numeric.prepare K N
  let a := adaptive r U batch lim (guard lim o.clock budget) c o.init u.value f.value init.value
  (Result.mk a.1.value (preparation+f.cost+u.cost+a.1.cost),
    Result.mk a.2.value (callWith 1+init.cost+callWith 3+a.2.cost+produce 1))

theorem Trial.execute (h : Trial U ax net batch lim budget xs i q H) (fit : Fitted r c) :
    beginTrial r U ax c batch lim budget xs i = (q,H) := by
  obtain ⟨_,_,_,a,rfl,rfl,_⟩ := h
  simp only [beginTrial,a.execute fit]

def bisect (r : LocalData (Fin N) K) (U : Service N V B K) (ax : Axis (Fin N))
    (c : Script X K D W o.stack) (batch lim budget : ℕ) (xs : List P) :
    ℕ → ℕ → ℕ → Result (Interrogation (Fin N) D) × Result (List (Table N K))
  | 0,lo,_ => (⟨⟨lo,[]⟩,test1+pass1+returnArgs 3⟩,stop N K)
  | n+1,lo,hi =>
    if lo < hi then
      let a := beginTrial r U ax c batch lim budget xs (midpoint lo hi)
      let ij := Conveyor.choose lo hi a.1.value.answer
      let t := bisect r U ax c batch lim budget xs n ij.1 ij.2
      (step a.1 t.1,retain a.2 t.2)
    else (⟨⟨lo,[]⟩,searchDone⟩,stop N K)

theorem Search.execute {v : Result (Interrogation (Fin N) D)} {m : Result (List (Table N K))}
    (f : Search U ax net batch lim budget xs i lo hi v m) (fit : Fitted r c) :
    bisect r U ax c batch lim budget xs i lo hi = (v,m) := by
  induction f with
  | halt => rw [bisect]
  | done e => rw [bisect,if_neg e]
  | next e h _ ih =>
    simp only [bisect,if_pos e,h.execute fit,ih]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
