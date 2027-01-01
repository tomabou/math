import FastLDMI.Blocking.Pipe.Tier.LiteInbox

/-! Append the new column pages after each ledger response and before any dependent action can observe that response. -/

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

def receiveLedger (a : Layout I q) (o : Arms.Dag.Order I) (A : I → I → K) :
    Ledger I D → Inbox I K → Result (Inbox I K)
  | .done,m => ⟨m,test1 + produce 1⟩
  | .send r x y,m =>
    let z := file a o A r.columns m
    let t := receiveLedger a o A x z.value
    let u := receiveLedger a o A y t.value
    ⟨u.value,readNode 3+fetch1+3*callWith 5+z.cost+t.cost+u.cost+produce 1⟩

theorem ledger_holds (a : Layout I q) (o : Arms.Dag.Order I)
    {r : Ledger I D} {m : Inbox I K} (e : Ledger.Fresh U r V) (h : holds a A m U) :
    holds a A (receiveLedger a o A r m).value V := by
  induction e generalizing m with
  | done => exact h
  | send _ _ _ _ ih jh => exact jh (ih (file_holds a o _ m h))

theorem ledger_time (a : Layout I q) (o : Arms.Dag.Order I)
    (A : I → I → K) (r : Ledger I D) (m : Inbox I K) :
    (receiveLedger a o A r m).cost ≤ 5 + 64*r.count + r.size*oneFile q := by
  induction r generalizing m with
  | done => simp only [receiveLedger,Ledger.count,Ledger.size,zero_mul];scalar_charges
  | send r x y ih jh =>
    have p := file_time a o A r.columns m
    have n := ih (file a o A r.columns m).value
    have t := jh (receiveLedger a o A x (file a o A r.columns m).value).value
    simp only [receiveLedger,Ledger.count,Ledger.size,Request.size,add_mul,mul_add]
    scalar_charges

/-- A packed lookup needs only the direct row pointer once delivered. -/
theorem holds_read (a : Layout I q) {m : Inbox I K} (v : holds a A m U)
    (e : i ∈ U) : (m i).map (Row.read a.area) = some (A i) := by
  rw [v i e,Option.map_some,Row.read_ok a.valid]

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

