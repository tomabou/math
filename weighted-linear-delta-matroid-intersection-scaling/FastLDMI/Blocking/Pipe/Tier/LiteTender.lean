import FastLDMI.Blocking.Pipe.Tier.LitePortSame

/-! A fresh numeric service session is allocated for each trial. The returned CPU clock excludes calls metered on the numeric side. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Hardware

open Station
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}

structure Backend (I K D : Type) where
  port : Port I K D
  seed : Result port.Table

namespace Backend

def pack (p : Backend I K D) (y : Result p.port.Table) :=
  MM.Result.mk y.value (callWith 1+p.seed.cost+callWith 3+y.cost+produce 1)

def invoice (p : Backend I K D) (l : Ledger I D) :=
  p.pack (p.port.feed l p.seed.value (fun _ => none)).1

def virtual (a : Layout I q) (o : Arms.Dag.Order I) (A : I → I → K) (D : Type) :
    Backend I K D :=
  ⟨Port.localCache a o A D,⟨(),0⟩⟩

def Valid (p : Backend I K D) (a : Layout I q) (o : Arms.Dag.Order I) (A : I → I → K) :=
  p.port.Same (virtual a o A D).port

theorem virtual_ok (a : Layout I q) (o : Arms.Dag.Order I) (A : I → I → K) (D : Type) :
    (virtual a o A D).Valid a o A :=
  fun _ _ _ _ => rfl

variable {p : Backend I K D} {a : Layout I q} {o : Arms.Dag.Order I}

theorem Valid.supplies (h : p.Valid a o A) : p.port.Supplies a.area A := by
  intro r y m C v
  rw [h r y () m]
  exact Port.cache_valid a o A D r () m C v

theorem Valid.estimate (h : p.Valid a o A) (l : Ledger I D)
    (y : p.port.Table) (m : Inbox I K) :
    (p.port.feed l y m).2 = receiveLedger a o A l m := by
  induction l generalizing y m with
  | done => rfl
  | send r v w ih jh =>
    rw [Port.feed]
    dsimp only [Port.thread]
    rw [h r y () m,ih,jh]
    rfl

end Backend


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

