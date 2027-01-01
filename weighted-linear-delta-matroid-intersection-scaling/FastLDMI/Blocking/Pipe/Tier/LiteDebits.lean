import FastLDMI.Blocking.Pipe.Tier.LiteAccounts

/-! The startup and page-packing costs are bounded by ledger volume and the number of sends. -/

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

variable {M : ℕ} {ls : List (Ledger I D)}

def trialBudget (w : Zone I X K) (rq : Room w.plan.slot) (n limit gas : ℕ) :=
  (n+1)*(1800*cells w) + 64*maxCalls limit (7*n+3) gas + 240*gas*rq.term + 100

theorem one_debit (μ : List X) (g : Pilot w rq hs) (e : 0 < limit)
    (l : Ledger I D) (v : Regulated rq.interval limit (7*hs.length+3) M l) :
    (startTrial μ g l).cost + 100 ≤ trialBudget w rq hs.length limit M := by
  have k : l.count ≤ maxCalls limit (7*hs.length+3) M := (Nat.le_div_iff_mul_le e).mpr v.sends
  have t : l.size * oneFile rq ≤ 240*M*rq.term := by
    have u := Nat.mul_le_mul_right rq.term (Nat.mul_le_mul_left 240 v.volume)
    exact (by unfold oneFile;ring_nf at u ⊢;exact u)
  have m := one_trial μ g l
  unfold trialBudget
  omega

theorem previous_time (μ : List X) (g : Pilot w rq hs) (e : 0 < limit)
    (h : ∀ l ∈ ls, Regulated rq.interval limit (7*hs.length+3) M l) :
    previous μ g ls ≤ 1 + ls.length * trialBudget w rq hs.length limit M := by
  induction ls with
  | nil => simp [previous,test1]
  | cons l ls ih =>
    obtain ⟨x,y⟩ := List.forall_mem_cons.mp h
    have k := ih y
    have t := one_debit μ g e l x
    rw [List.length_cons,Nat.add_mul,one_mul]
    simp only [previous]
    scalar_charges

theorem account_time (μ : List X) (g : Pilot w rq hs) (e : 0 < limit)
    (h : ∀ l ∈ ls, Regulated rq.interval limit (7*hs.length+3) M l) :
    (account μ g ls).cost ≤ 5 + ls.length * trialBudget w rq hs.length limit M := by
  cases ls with
  | nil => simp only [account,List.length_nil,zero_mul];scalar_charges
  | cons l ls =>
    obtain ⟨x,y⟩ := List.forall_mem_cons.mp h
    have k := previous_time μ g e y
    have t := one_debit μ g e l x
    rw [List.length_cons,Nat.add_mul,one_mul]
    simp only [account]
    scalar_charges

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

