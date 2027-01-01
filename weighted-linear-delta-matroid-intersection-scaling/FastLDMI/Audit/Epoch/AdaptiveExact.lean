import FastLDMI.Audit.Epoch.Adaptive

/-! The physically ordered computation preserves the full result records,
so the control clock and the numerical clock cannot be varied separately. -/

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

variable {r : LocalData (Fin N) K} {q : Result (ArrivalLog (Fin N) D R)}
    {y : Tags τ} {H : Result (Table N K)}

theorem Synchronized.execute
    (h : Synchronized A U batch cap net fuel s z xs ts C M q y H)
    (fit : Fitted r c) : adaptive r U batch cap fuel c s xs C M = (q,H) := by
  induction h with
  | finish => rw [adaptive]
  | stop => rw [adaptive]
  | @exit _ _ _ _ _ _ _ _ _ _ _ _ _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ table draw _ done ih =>
    rw [adaptive]
    dsimp only
    rw [pulled table e fit.1 fit.2.1 draw,ih fit.2.2]
    dsimp only
    rw [if_pos done]
  | @again _ _ _ _ _ _ _ _ _ _ _ _ _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ table draw _ stay _ ih jh =>
    rw [adaptive]
    dsimp only
    rw [pulled table e fit.1 fit.2.1 draw,ih fit.2.2]
    dsimp only
    rw [if_neg stay]
    rw [jh fit]

theorem adaptive_eq (ok : U.Valid n) (val : U.value = A) (batch cap fuel : ℕ)
    (ready : Prepared C net s z) (haveTable : stores A M C)
    (input : a.ready C xs ts) (fit : Fitted r c) :
    let t := tour batch cap fuel c s xs C
    adaptive r U batch cap fuel c s xs C M = (t,U.run t.value.ledger M) := by
  obtain ⟨_,_,_,h,_⟩ := synchronize ok val batch cap fuel ready haveTable input
  rw [h.execute fit,h.erase.2,h.erase.1]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
