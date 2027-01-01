import FastLDMI.Blocking.Pipe.Tier.LiteFresh

/-! The static depth and the public bound suffice for the run even with all terminal marks. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {code : Controller L₀ W₀ p}

variable {bill₁ bill₂ : Spool.Bill I}
    {limit mask n₁ n₂ budget path lo hi index amount : ℕ}
    {w₀ : Assembly I P}
    {logs : List (Ledger I D)} {times : List (Spool.Bill I × ℕ)}

variable {X : Type} [Fintype X] [LinearOrder X]
  {μ : List X} {hs : List (Finset I)} {link : Memo.Link X I K}
  {bids : List (Bid D I K)} {out : Ending D link} {loads : List Census}

/-- Extra multiplication by the terminal budget, due to source probes at the base. -/
def reserve (storage depth k limit : ℕ) :=
  publicBudget storage depth k limit + k * serialBudget storage

def select (w : Zone I X K) (μ : List X) (hs : List (Finset I))
    (storage k limit : ℕ) (code : Script I K D k W (stack w μ hs D).stack)
    (bids : List (Bid D I K)) : MM.Result (Decision I D) :=
  let n := lengthRun hs
  let fuel := reserve storage n.value k limit
  let z := decidePrefix w.dia (w₀:=stack w μ hs D) k code limit fuel bids
  ⟨z.value,indexBudgetTime+n.cost+z.cost+4*arith1⟩

structure Found (k limit depth W names : ℕ) (bids : List (Bid D I K))
    (out : Ending D link) (bill : Spool.Bill I) (r : MM.Result (Decision I D)) : Prop where
  position : r.value.position = expected bids out
  answer : r.value.answer = out.winner.isSome
  fetched : bill.columns ⊆ r.value.cache
  runs : r.value.record.length ≤ searches bids.length
  volume : ∀ l ∈ r.value.record, Regulated k limit (7*depth+3)
    (totalGas k limit (7*depth+3) bill) l
  time : r.cost ≤ forwardWork W names bids.length depth limit (totalGas k limit (7*depth+3) bill)+4*arith1


theorem select_spec (w : Zone I X K)
    (t : Timed w.flag w.plan w.matrix w.sources w.live μ w.ports cap hs w.stamp
      bids out loads bill)
    (s : Scan w.plan.row w.sources w.live w.stamp link link.first w.plan.base bids out)
    (g : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs link)
    (v : 2 * Fintype.card I + 2 * bids.length + hs.length ≤ cap)
    (j : Test (lead w.flag w.matrix w.sources w.plan μ w.ports w.live hs w.stamp)
      (taken out) out.winner.isSome (markTime bill n))
    (z : n ≤ serialBudget (out.volume (w.live \ w.sources) w.plan.base hs.length))
    (k : ℕ) (e : 0 < limit) (code : Script I K D k W (stack w μ hs D).stack) :
    Found k limit hs.length W w.dia.len bids out (markTime bill n)
      (select w μ hs cap k limit code bids) := by
  have h := fuel_bound t s v k limit
  have p := stack_ok (D:=D) w g j (us:=taken out) (by simp)
  have a := decidePrefix_spec w.dia code p t.passes e
    (budget:=reserve cap hs.length k limit) (by
      rw [stack_depth,reserve]
      refine le_trans ?_ (Nat.add_le_add h (Nat.mul_le_mul_left k
        (z.trans (by have := s.storage v;unfold serialBudget;omega : _ ≤ serialBudget cap))))
      unfold totalGas
      rw [Bill.unspent,Bill.unspent]
      simp only [markTime,Nat.mul_add];omega)
  rw [stack_depth] at a
  obtain ⟨x,y,z,r,m,c⟩ := a
  simp only [select,length_value]
  refine ⟨?_,y,z,r,m,?_⟩
  · simpa only [cutoff,taken_length] using x
  dsimp only [forwardWork]
  have := length_time hs
  omega

theorem last_select (w : Zone I X K) (k : ℕ)
    (code : Script I K D k W (stack w μ hs D).stack) :
    Numeric.FreshFinal (select w μ hs cap k limit code bids).value :=
  last_trial _ _ _ _ _

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

