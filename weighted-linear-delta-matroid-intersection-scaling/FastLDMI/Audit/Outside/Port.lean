import FastLDMI.Blocking.Pipe.Tier.LiteRun

/-!
# One scalar thread per request

Coalesce both meters of a reply. The recursion below calls `serve` just
once and gives the returned handles to its child, then to its continuation.
`ledger_exact` is a value *and* charge identity. The coalesced meter is
for accounting only. It is not an instruction for adding counters.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D : Type}

open Flow

def reply (p : Port I K D) (v : p.Reply) : Result (p.Table × Station.Inbox I K) :=
  ⟨(v.1.value,v.2.value),v.1.cost+v.2.cost⟩

def closeTime := (test1+produce 1)+(test1+produce 1)

def threadTime := (readNode 3+fields 5+3*callWith 3+produce 1)+
    (readNode 3+fetch1+3*callWith 5+produce 1)

theorem wind_exact (p : Port I K D) (y : p.Table) (m : Station.Inbox I K) :
    reply p (p.wind y m) = ⟨(y,m),closeTime⟩ := rfl

theorem thread_exact (p : Port I K D) (x y z : p.Reply) :
    reply p (p.thread x y z) =
      ⟨(reply p z).value,threadTime+(reply p x).cost+(reply p y).cost+(reply p z).cost⟩ := by
  unfold reply Port.thread threadTime
  congr 1
  dsimp only
  omega

def issue (p : Port I K D) : Ledger I D → p.Table → Station.Inbox I K →
    Result (p.Table × Station.Inbox I K)
  | .done,y,m => ⟨(y,m),closeTime⟩
  | .send r x z,y,m =>
    let a := reply p (p.serve r y m)
    let b := issue p x a.value.1 a.value.2
    let c := issue p z b.value.1 b.value.2
    ⟨c.value,threadTime+a.cost+b.cost+c.cost⟩

theorem ledger_exact (p : Port I K D) (d : Ledger I D) (y : p.Table) (m : Station.Inbox I K) :
    issue p d y m = reply p (p.feed d y m) := by
  induction d generalizing y m with
  | done => rfl
  | send r x z ih jh =>
    simp only [issue,Port.feed,ih,jh,thread_exact]
    rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
