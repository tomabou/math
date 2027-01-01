import FastLDMI.Audit.Epoch.Session

/-! Projecting a synchronized run recovers both original results,
including the exact two clocks billed at period level. -/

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

variable {r : Result (ArrivalLog (Fin N) D R)} {z' : Tags τ} {H : Result (Table N K)}

theorem Synchronized.erase (h : Synchronized A U batch cap net fuel s z xs ts C M r z' H) :
    r = tour batch cap fuel c s xs C ∧ H = U.run r.value.ledger M := by
  induction h with
  | finish => exact ⟨by rw [tour], by rw [atEnd,Service.run];rfl⟩
  | stop => exact ⟨by rw [tour], by rw [atLimit,Service.run];rfl⟩
  | exit p d g e ih =>
    constructor
    · rw [tour]
      dsimp only
      rw [←d.timed,←ih.1,if_pos e]
    · simp only [absorb,Service.run,charge,quiet,ih.2]
  | again p d g e h ih jh =>
    constructor
    · rw [tour]
      dsimp only
      rw [←d.timed,←ih.1,if_neg e,jh.1]
    · simp only [rerun,Service.run,charge,jh.2,ih.2]

theorem Synchronized.exact_cost
    (h : Synchronized A U batch cap net fuel s z xs ts C M r z' H) :
    r.cost + H.cost = (tour batch cap fuel c s xs C).cost +
      (U.run (tour batch cap fuel c s xs C).value.ledger M).cost := by
  rw [h.erase.2,h.erase.1]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
