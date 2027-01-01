import FastLDMI.Audit.Epoch.Recorded

/-! Compose bisection and replay. A witness is an actual numerical table
returned by the final paid trial, together with checks of every event
against its stock, before invoking the existing readback code. -/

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

abbrev Output (N : ℕ) (D K : Type) := Result (Decision (Fin N) D × Resolution D (Fin N) K)

def ProcedureRun (U : Service N V B K) (w : Zone (Fin N) X K) (u : w.stock = ∅)
    (μ : List X) (hs : List (Finset (Fin N))) (cap batch lim : ℕ)
    (bs : List (Bid D (Fin N) K)) (p : Output N D K) (r : Result (List (Table N K))) :=
  let a := conveyor w μ hs D
  ∃ q m ms, Choice U w u μ hs cap batch lim bs q r ∧
    r.value = m::ms ∧ stores w.matrix m q.value.cache ∧
    let xs := (copyBefore q.value.position bs).value
    ∃ s, Replay (stackCode w μ hs D) a.init xs q.value.answer s ∧
      Recorded q.value.cache (wired w u μ hs D) a.init (blank a.stack) xs
        (xs.map (fun _ => localTag (Fin N))) s.value ∧
      ∃ t, ReadBack w hs bs (stripRun w μ hs s.value).value t ∧ p = postage w μ hs bs q s t

variable {u : w.stock = ∅} {p : Output N D K}

theorem ProcedureRun.erase (h : ProcedureRun U w u μ hs cap batch lim bs p r) :
    Procedure w μ hs cap batch lim bs p ∧ r = rounds U p.value.1 := by
  obtain ⟨q,_,_,h,_,_,s,v,_,t,k,rfl⟩ := h
  refine ⟨?_,h.erase.2.1⟩
  rw [h.erase.1] at v ⊢
  exact ⟨s,v,t,k,rfl⟩

theorem procedure_online (ok : U.Valid n) (val : U.value = w.matrix)
    (g : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs link)
    (u : w.stock = ∅) (e : 0 < lim)
    (len : 2 * Fintype.card (Fin N) + 2 * bs.length + hs.length ≤ cap)
    {out : Ending D link} {loads : List Census} {gas : Spool.Bill (Fin N)}
    (scan : Scan w.plan.row w.sources w.live w.stamp link link.first w.plan.base bs out)
    (time : Timed w.flag w.plan w.matrix w.sources w.live μ w.ports cap hs w.stamp
      bs out loads gas)
    (h : Procedure w μ hs cap batch lim bs p) :
    ProcedureRun U w u μ hs cap batch lim bs p (rounds U p.value.1) := by
  let q := select w μ hs cap batch lim bs
  have sel := select_online ok val g u batch lim bs
  obtain ⟨m,ms,r,d⟩ := sel.erase.2.2
  obtain ⟨s,v,t,l,rfl⟩ := h
  refine ⟨q,m,ms,sel,r,d,s,v,?_,t,l,rfl⟩
  have x := select_spec w time scan g len batch e
  have i : (copyBefore q.value.position bs).value = taken out := by
    rw [copy_value]
    dsimp only [q]
    rw [x.position]
    simpa only [cutoff,taken_length] using cutoff_take time.passes
  have z := conveyor_ok (D:=D) w g time.executed (us:=taken out) (by simp)
  have a : Spool.Exact (conveyor w μ hs D).stack (conveyor w μ hs D).init
      (copyBefore q.value.position bs).value q.value.answer gas := by
    rw [i,show q.value.answer = out.winner.isSome from x.answer]
    exact z
  exact (covered_replay v a (prepared_stack g u D) x.fetched (plain_batch _ _)).1

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
