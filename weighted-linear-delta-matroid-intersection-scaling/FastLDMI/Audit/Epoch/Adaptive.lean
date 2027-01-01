import FastLDMI.Audit.Epoch.Physical
import FastLDMI.Audit.Epoch.Run

/-! Fully ordered checkpoint recursion. The table passed to the child
is the one computed by the current request. On resumption the parent
gets the returned table. Neither a ledger nor a transcript is an input. -/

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
    {U : Service N V B K} {M : Table N K} {A : Table N K}
    {C E : Finset (Fin N)} {τ : Tower (Fin N) P R}
    {c : Script X K D W τ} {a : Signal (Fin N) P} {z : Tags τ}
    {net : Network A c a} {ts : List (Tag (Fin N))}

variable {r : LocalData (Fin N) K}

theorem pulled {w : Zone (Fin N) X K} {p : Driver (Fin N) P Q R}
    {k : Controller w p} {a : Signal (Fin N) P} {b : Signal (Fin N) Q}
    {f : Rule k a b} {l : Receipt (Fin N) K D Q} {u v : Tag (Fin N)}
    {us vs ys : List (Tag (Fin N))} {d : Result (Delivery (Fin N) D P Q R)}
    (h : stores A M C) (same : w.matrix = A)
    (fit : Local r w) (blank : w.stock = ∅)
    (g : Draw f l batch cap C s u xs us d v vs ys) :
    physicalPump r M k l batch cap C s xs = d := by
  obtain ⟨_,q,_,_⟩ := g.guarded
  rw [physicalPump_eq fit blank (M:=M) (by rw [same];exact h) q]
  exact g.timed.symm

def adaptive (r : LocalData (Fin N) K) (U : Service N V B K) (batch cap : ℕ) :
    ℕ → {P R : Type} → {τ : Tower (Fin N) P R} → Script X K D W τ →
    R → List P → Finset (Fin N) → Table N K →
    Result (ArrivalLog (Fin N) D R) × Result (Table N K)
  | _,_,_,_,.finish,s,xs,C,M => (atEnd s xs C,quiet M)
  | 0,_,_,_,.layer _ _ _ _,s,_,C,M => (atLimit s C,quiet M)
  | i+1,_,_,_,.layer g label k child,s,xs,C,M =>
    let a := physicalPump r M k label batch cap C s.1 xs
    let t := U.supply a.value.request M
    let b := adaptive r U batch cap i child s.2 a.value.sent a.value.cache t.value
    if b.1.value.answer || !a.value.hard then
      (absorb a b.1,charge t b.2 (quiet b.2.value))
    else
      let c := adaptive r U batch cap i (.layer g label k child)
        (a.value.state,b.1.value.state) a.value.rest b.1.value.cache b.2.value
      (rerun a b.1 c.1,charge t b.2 c.2)
termination_by structural fuel _ _ _ _ _ _ _ _ => fuel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
