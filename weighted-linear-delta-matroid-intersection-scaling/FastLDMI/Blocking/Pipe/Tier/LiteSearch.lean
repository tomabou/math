import FastLDMI.Blocking.Pipe.Tier.LiteEngine

/-! Certified prefix selection using only the compiled controllers and public trial bounds. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}

variable {out : Ending D ln} {loads : List Census}

def search (μ : List X) (g : Pilot w rq hs) (storage limit : ℕ) (bids : List (Bid D I K)) :
    Result (Decision I D) :=
  let n := lengthRun hs
  let fuel := reserve storage n.value rq.interval limit
  let z := Flow.decidePrefix w.dia (w₀:=engine μ g D) rq.interval (compiled μ g D) limit fuel bids
  ⟨z.value,indexBudgetTime + n.cost + z.cost + 4*arith1⟩

theorem search_spec (u : Pilot w rq hs)
    (t : Timed w.flag w.plan w.matrix w.sources w.live μ w.ports cap hs w.stamp
      bids out loads bill)
    (s : Scan w.plan.row w.sources w.live w.stamp ln ln.first w.plan.base bids out)
    (g : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs ln)
    (v : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (j : Test (lead w.flag w.matrix w.sources w.plan μ w.ports w.live hs w.stamp)
      (taken out) out.winner.isSome (markTime bill n))
    (z : n ≤ serialBudget (out.volume (w.live \ w.sources) w.plan.base hs.length))
    (e : 0 < limit) :
    Flow.Found rq.interval limit hs.length rq.term w.dia.len bids out (markTime bill n)
      (search μ u cap limit bids) := by
  have h := fuel_bound t s v rq.interval limit
  have p := physical u g j
  have a := Flow.decidePrefix_spec w.dia (compiled μ u D) p t.passes e
    (budget:=reserve cap hs.length rq.interval limit) (by
      rw [clock,reserve]
      refine le_trans ?_ (Nat.add_le_add h (Nat.mul_le_mul_left rq.interval
        (z.trans (by have := s.storage v;unfold serialBudget;omega : _ ≤ serialBudget cap))))
      unfold totalGas
      rw [Bill.unspent,Bill.unspent]
      simp only [markTime,Nat.mul_add];omega)
  rw [clock] at a
  obtain ⟨x,y,z,r,m,c⟩ := a
  simp only [search,length_value]
  refine ⟨?_,y,z,r,m,?_⟩
  · simpa only [cutoff,taken_length] using x
  dsimp only [forwardWork]
  have := length_time hs
  omega

theorem freshSearch (μ : List X) (g : Pilot w rq hs) (cap limit : ℕ) (bids : List (Bid D I K)) :
    Numeric.FreshFinal (search μ g cap limit bids).value :=
  last_trial _ _ _ _ _

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

