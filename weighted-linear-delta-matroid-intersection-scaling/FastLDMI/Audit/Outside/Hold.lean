import FastLDMI.Audit.Outside.EpochDrive
import FastLDMI.Audit.Epoch.Live
import FastLDMI.Audit.Outside.Decode

/-!
# The actual epoch caller of the pull stack

The final table is already the just-issued numerical result. The proof
retains that very handle without choosing a witness or searching a list.
The two loads following the search are for the position and this table.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit.Demand
open Finset LDMI Micro Arms.Dag Spool Control
open MM (Result)
open Numeric
noncomputable section

variable {X V B K D : Type} [LinearOrder X] [Field K] [DecidableEq K] [Fintype X]
    {N cap batch lim : ℕ} {U : Service N V B K} {w : Zone (Fin N) X K}
    {μ : List X} {hs : List (Finset (Fin N))} {bs : List (Bid D (Fin N) K)}
    {data : LocalData (Fin N) K} {p p' : Output N D K}
    {r r' : Result (List (Table N K))}

def hold (r : LocalData (Fin N) K) (U : Service N V B K)
    (w : Zone (Fin N) X K) (μ : List X) (hs : List (Finset (Fin N)))
    (cap batch lim : ℕ) (bs : List (Bid D (Fin N) K)) :=
  let h := lengthRun hs
  let budget := publicBudget cap h.value batch lim
  let n := lengthRun bs
  let c := stackCode w μ hs D
  let q := bisect (o:=conveyor w μ hs D) r U w.dia c batch lim budget bs (n.value+1) 0 (n.value+1)
  let u := beginTrial (o:=conveyor w μ hs D) r U w.dia c batch lim budget bs q.1.value.position
  let f := Decision.mk q.1.value.position u.1.value.answer u.1.value.cache
    (u.1.value.ledger::q.1.value.record)
  let fee := searchSetup+n.cost+q.1.cost+u.1.cost
  (Result.mk f (indexBudgetTime+h.cost+fee),retain u.2 q.2,u.2.value)

theorem hold_exact (data : LocalData (Fin N) K) (U : Service N V B K)
    (w : Zone (Fin N) X K) (μ : List X) (hs : List (Finset (Fin N)))
    (cap batch lim : ℕ) (bs : List (Bid D (Fin N) K)) :
    let z := hold data U w μ hs cap batch lim bs
    online data U w μ hs cap batch lim bs = (z.1,z.2.1) ∧ z.2.1.value.head? = some z.2.2 :=
  ⟨rfl,rfl⟩

def Process (data : LocalData (Fin N) K) (U : Service N V B K)
    (w : Zone (Fin N) X K) (μ : List X) (hs : List (Finset (Fin N)))
    (cap batch lim : ℕ) (bs : List (Bid D (Fin N) K)) (p : Output N D K)
    (r : Result (List (Table N K))) :=
  let z := hold data U w μ hs cap batch lim bs
  let q := z.1
  let m := z.2.2
  let a := conveyor w μ hs D
  let u := copyBefore q.value.position bs
  ∃ answer s, Run data m (stackCode w μ hs D) a.init u.value answer s ∧
    let v := stripRun w μ hs s.value
    ∃ t, Tokens.Read data m w hs bs v.value t ∧
      p = ⟨(q.value,t.value),callWith 7+q.cost+fields 2+callWith 2+u.cost+callWith 4+s.cost+
         callWith 4+v.cost+callWith 4+t.cost+formNode 2+produce 1⟩ ∧ r = z.2.1

theorem Process.unique (h : Process data U w μ hs cap batch lim bs p r)
    (v : Process data U w μ hs cap batch lim bs p' r') : p = p' ∧ r = r' := by
  obtain ⟨_,_,a,_,t,rfl,rfl⟩ := h
  obtain ⟨_,_,b,_,u,rfl,rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := a.unique b
  cases t.unique u
  exact ⟨rfl,rfl⟩

theorem process (h : Live data U w μ hs cap batch lim bs p r) :
    Process data U w μ hs cap batch lim bs p r := by
  obtain ⟨rfl,m,ms,a,s,b,t,i,rfl⟩ := h
  obtain ⟨v,g⟩ := hold_exact data U w μ hs cap batch lim bs
  rw [v] at a
  have y := congrArg List.head? a
  rw [g] at y
  cases Option.some.inj y
  exact ⟨_,_,served b,_,Tokens.read i,rfl,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit.Demand
