import FastLDMI.Audit.Epoch.PhysicalReplay
import FastLDMI.Audit.Epoch.Procedure
import FastLDMI.Audit.Epoch.ReadBack

/-! The paid bisection returns its table together with its decision.
The successful trial's table handle is retained for synchronous replay. -/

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
    {w : Zone (Fin N) X K} {hs : List (Finset (Fin N))}
    {link : Memo.Link X (Fin N) K}
    {bs : List (Bid D (Fin N) K)} {d : Result (Decision (Fin N) D)} {r : Result (List (Table N K))}

variable {data : LocalData (Fin N) K} {u : w.stock = ∅}
    {p p' : Output N D K} {r' : Result (List (Table N K))}

def Live (data : LocalData (Fin N) K) (U : Service N V B K)
    (w : Zone (Fin N) X K) (μ : List X) (hs : List (Finset (Fin N)))
    (cap batch lim : ℕ) (bs : List (Bid D (Fin N) K)) (p : Output N D K)
    (r : Result (List (Table N K))) :=
  let z := online data U w μ hs cap batch lim bs
  let a := conveyor w μ hs D
  let xs := (copyBefore z.1.value.position bs).value
  r = z.2 ∧ ∃ m ms, z.2.value = m::ms ∧
    ∃ s, ReplayOn data m (stackCode w μ hs D) a.init xs z.1.value.answer s ∧
      ∃ t, ReplayMarks.ReadBack data m w hs bs (stripRun w μ hs s.value).value t ∧ p = postage w μ hs bs z.1 s t

theorem Live.unique (h : Live data U w μ hs cap batch lim bs p r)
    (v : Live data U w μ hs cap batch lim bs p' r') : p = p' ∧ r = r' := by
  obtain ⟨rfl,_,_,a,s,b,t,i,rfl⟩ := h
  obtain ⟨rfl,_,_,e,s',b',t',i',rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := List.cons.inj (a.symm.trans e)
  cases b.unique b'
  cases i.unique i'
  exact ⟨rfl,rfl⟩

theorem ProcedureRun.execute (h : ProcedureRun U w u μ hs cap batch lim bs p r)
    (fit : Fitted data (stackCode w μ hs D)) :
    Live data U w μ hs cap batch lim bs p r := by
  obtain ⟨q,m,ms,a,e,g,s,k,t,i,l,rfl⟩ := h
  simp only [Live,a.execute fit]
  exact ⟨trivial,m,ms,e,s,recorded_execution t k fit g,i,
    ReplayMarks.readback (ReplayMarks.stack t fit g) l,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
