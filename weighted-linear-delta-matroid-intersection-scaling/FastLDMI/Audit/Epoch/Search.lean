import FastLDMI.Audit.Epoch.Trial

/-! The next midpoint depends only on the answer returned by the
already served call. A table is retained for each of the billed trials. -/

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

def retain (m : Result (Table N K)) (r : Result (List (Table N K))) :=
  Result.mk (m.value::r.value)
    (readNode 2+callWith 1+m.cost+callWith 2+r.cost+push1+produce 1)

def stop (N : ℕ) (K : Type) : Result (List (Table N K)) := ⟨[],test1+produce 1⟩

def step (r : Result (ArrivalLog (Fin N) D R)) (u : Result (Interrogation (Fin N) D)) :
    Result (Interrogation (Fin N) D) :=
  ⟨⟨u.value.position,r.value.ledger::u.value.record⟩,searchStep+r.cost+u.cost⟩

inductive Search (U : Service N V B K) (ax : Axis (Fin N))
    (net : Network A c (plain (Fin N) P)) (batch lim budget : ℕ) (xs : List P) :
    ℕ → ℕ → ℕ → Result (Interrogation (Fin N) D) → Result (List (Table N K)) → Prop
  | halt {lo hi} :
      Search U ax net batch lim budget xs 0 lo hi ⟨⟨lo,[]⟩,test1+pass1+returnArgs 3⟩ (stop N K)
  | done {i lo hi} : ¬lo < hi →
      Search U ax net batch lim budget xs (i+1) lo hi ⟨⟨lo,[]⟩,searchDone⟩ (stop N K)
  | next {i lo hi q t u r} : lo < hi →
      Trial U ax net batch lim budget xs (midpoint lo hi) q t →
      Search U ax net batch lim budget xs i (Conveyor.choose lo hi q.value.answer).1
        (Conveyor.choose lo hi q.value.answer).2 u r →
      Search U ax net batch lim budget xs (i+1) lo hi (step q u) (retain t r)

theorem Search.erase {v : Result (Interrogation (Fin N) D)} {m : Result (List (Table N K))}
    (f : Search U ax net batch lim budget xs i lo hi v m) :
    v = locateRun ax c batch lim budget xs i lo hi ∧
      m = walk (Numeric.execution U) v.value.record := by
  induction f with
  | halt => exact ⟨by rw [locateRun],by rw [walk];rfl⟩
  | done e => exact ⟨by rw [locateRun,if_neg e],by rw [walk];rfl⟩
  | next e h _ ih =>
    refine ⟨?_,?_⟩
    · rw [locateRun,if_pos e,←h.erase.1]
      dsimp only
      rw [←ih.1]
      rfl
    simp only [step,retain,h.erase.2.1,ih.2,walk]

theorem search (ok : U.Valid n) (val : U.value = A)
    (ready : Prepared ∅ net o.init (blank o.stack)) (ax : Axis (Fin N))
    (batch lim budget : ℕ) (xs : List P) (i lo hi : ℕ) :
    let v := locateRun ax c batch lim budget xs i lo hi
    Search U ax net batch lim budget xs i lo hi v (walk (Numeric.execution U) v.value.record) := by
  induction i generalizing lo hi with
  | zero =>
    simp only [locateRun,walk];exact .halt
  | succ i ih =>
    simp only [locateRun]
    split
    next e =>
      simp only [walk]
      exact .next e (trial ok val ready ax batch lim budget xs (midpoint lo hi)) (ih _ _)
    next e => simp only [walk];exact .done e

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
