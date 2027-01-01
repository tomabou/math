import FastLDMI.Audit.Epoch.Decision

/-! Online selection on an installed stack of the accounting machine. -/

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

def Choice (U : Service N V B K) (w : Zone (Fin N) X K) (u : w.stock = ∅)
    (μ : List X) (hs : List (Finset (Fin N))) (cap batch lim : ℕ)
    (bs : List (Bid D (Fin N) K)) (d : Result (Decision (Fin N) D))
    (r : Result (List (Table N K))) :=
  let n := lengthRun hs
  let fuel := publicBudget cap n.value batch lim
  ∃ q, DecisionRun U w.dia (o:=conveyor w μ hs D) (wired w u μ hs D) batch lim fuel bs q r ∧
    d = ⟨q.value,indexBudgetTime+n.cost+q.cost⟩

theorem Choice.erase {u : w.stock = ∅} (h : Choice U w u μ hs cap batch lim bs d r) :
    d = select w μ hs cap batch lim bs ∧ r = rounds U d.value ∧
    ∃ m ms, r.value = m::ms ∧ stores w.matrix m d.value.cache := by
  obtain ⟨q,t,rfl⟩ := h
  exact ⟨by simp only [select,←t.erase.1],t.erase.2⟩

theorem select_online (ok : U.Valid n) (val : U.value = w.matrix)
    (h : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs link)
    (u : w.stock = ∅) (batch lim : ℕ) (bs : List (Bid D (Fin N) K)) :
    let q := select w μ hs cap batch lim bs
    Choice U w u μ hs cap batch lim bs q (rounds U q.value) := by
  exact ⟨_,EpochAudit.decide ok val (o:=conveyor w μ hs D) (prepared_stack h u D) w.dia
    batch lim (publicBudget cap (lengthRun hs).value batch lim) bs,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
