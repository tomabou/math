import FastLDMI.Audit.Epoch.Draw

/-! Synchronized delivery on the numerical controller. After producing
a request one calls the actual numeric `supply`, then descends. The next
producer receives the updated table. Only the exposed controller result
determines whether the parent must resume. -/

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

def quiet (M : Table N K) : Result (Table N K) := ⟨M,test1+produce 1⟩

def charge (a b c : Result (Table N K)) : Result (Table N K) :=
  ⟨c.value,readNode 3+fields 5+3*callWith 3+a.cost+b.cost+c.cost+produce 1⟩

theorem supply_before (h : U.Valid n) (e : U.value = A)
    {q : Request (Fin N) D} (p : stores A M C) (d : C ∪ q.columns.toFinset = E) :
    stores A (U.supply q M).value E := by
  rw [h.ready,e,←d]
  exact install_stores p _

inductive Synchronized (A : Table N K) (U : Service N V B K) (batch cap : ℕ) :
    {P R : Type} → {τ : Tower (Fin N) P R} → {c : Script X K D W τ} →
    {a : Signal (Fin N) P} → Network A c a →
    ℕ → R → Tags τ → List P → List (Tag (Fin N)) → Finset (Fin N) → Table N K →
    Result (ArrivalLog (Fin N) D R) → Tags τ → Result (Table N K) → Prop
  | finish {fuel s z xs ts C M} : stores A M C →
      Synchronized A U batch cap .endpt fuel s z xs ts C M (atEnd s xs C) z (quiet M)
  | stop {P Q R J} {w : Zone (Fin N) X K} {p : Driver (Fin N) P Q R}
      {k : Controller w p} {v : Tower (Fin N) Q J} {d : Script X K D W v}
      {a : Signal (Fin N) P} {b : Signal (Fin N) Q} {g : w.size ≤ W}
      {l : Receipt (Fin N) K D Q} {e : w.matrix = A} {f : Rule k a b} {child : Network A d b}
      {s z xs ts C M} : stores A M C →
      Synchronized A U batch cap (.layer (bound:=g) (l:=l) e f child)
        0 s z xs ts C M (atLimit s C) z (quiet M)
  | exit {P Q R J} {w : Zone (Fin N) X K} {p : Driver (Fin N) P Q R}
      {k : Controller w p} {v : Tower (Fin N) Q J} {d : Script X K D W v}
      {a : Signal (Fin N) P} {b : Signal (Fin N) Q} {g : w.size ≤ W}
      {l : Receipt (Fin N) K D Q} {e : w.matrix = A} {f : Rule k a b} {child : Network A d b}
      {i s r z y xs ts C M q t u j m y' H} :
      stores A M C →
      Draw f l batch cap C s z xs ts q t u j →
      Synchronized A U batch cap child i r y q.value.sent j q.value.cache
        (U.supply q.value.request M).value m y' H →
      (m.value.answer || !q.value.hard) = true →
      Synchronized A U batch cap (.layer (bound:=g) (l:=l) e f child)
        (i+1) (s,r) (z,y) xs ts C M (absorb q m) (t,y')
          (charge (U.supply q.value.request M) H (quiet H.value))
  | again {P Q R J} {w : Zone (Fin N) X K} {p : Driver (Fin N) P Q R}
      {k : Controller w p} {v : Tower (Fin N) Q J} {d : Script X K D W v}
      {a : Signal (Fin N) P} {b : Signal (Fin N) Q} {g : w.size ≤ W}
      {l : Receipt (Fin N) K D Q} {e : w.matrix = A} {f : Rule k a b} {child : Network A d b}
      {i s r z y xs ts C M q t u j m y' H v' tag B'} :
      stores A M C →
      Draw f l batch cap C s z xs ts q t u j →
      Synchronized A U batch cap child i r y q.value.sent j q.value.cache
        (U.supply q.value.request M).value m y' H →
      (m.value.answer || !q.value.hard) ≠ true →
      Synchronized A U batch cap (.layer (bound:=g) (l:=l) e f child)
        i (q.value.state,m.value.state) (t,y') q.value.rest u m.value.cache H.value v' tag B' →
      Synchronized A U batch cap (.layer (bound:=g) (l:=l) e f child)
        (i+1) (s,r) (z,y) xs ts C M (rerun q m v') tag (charge (U.supply q.value.request M) H B')

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
