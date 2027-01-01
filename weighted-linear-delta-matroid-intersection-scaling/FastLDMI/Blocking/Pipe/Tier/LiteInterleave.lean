import FastLDMI.Blocking.Pipe.Tier.LiteReceive

/-! Numerical and CPU ledgers compose pointwise. Packing uses each returned table at its own request, without a look-ahead into later deliveries. -/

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

open Numeric
variable {V₀ W₁ : Type} {N t₀ : ℕ} {service : Service N V₀ W₁ K}
    {ord : Arms.Dag.Order (Fin N)} {a₀ : Layout (Fin N) q}

/-- Two threaded tables, one for the numerical service and one for the
page handles. Separate counters allow the enclosing schedule to
charge matrix work at its own rate. -/
def interleave (a : Layout (Fin N) q) (o : Arms.Dag.Order (Fin N)) (s : Service N V₀ W₁ K) :
    Ledger (Fin N) D → Table N K → Inbox (Fin N) K →
    Result (Table N K) × Result (Inbox (Fin N) K)
  | .done,y,m => (⟨y,test1+produce 1⟩,⟨m,test1+produce 1⟩)
  | .send r x z,y,m =>
    let f := s.supply r y
    let p := file a o f.value r.columns m
    let t := interleave a o s x f.value p.value
    let u := interleave a o s z t.1.value t.2.value
    (⟨u.1.value,readNode 3+fields 5+3*callWith 3+f.cost+t.1.cost+u.1.cost+produce 1⟩,
     ⟨u.2.value,readNode 3+fetch1+3*callWith 5+p.cost+t.2.cost+u.2.cost+produce 1⟩)

theorem interleave_exact (g : service.Valid t₀) (a : Layout (Fin N) q)
    (o : Arms.Dag.Order (Fin N)) (r : Ledger (Fin N) D) (y : Table N K) (m : Inbox (Fin N) K) :
    interleave a o service r y m =
      (service.run r y,receiveLedger a o service.value r m) := by
  induction r generalizing y m with
  | done => rfl
  | send r x z ih jh =>
    have e : file a o (service.supply r y).value r.columns m =
        file a o service.value r.columns m := by
      apply file_only
      intro i l
      rw [g.ready,Numeric.install_value,if_pos l]
    simp only [interleave,e,ih,jh,Service.run,receiveLedger]

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

