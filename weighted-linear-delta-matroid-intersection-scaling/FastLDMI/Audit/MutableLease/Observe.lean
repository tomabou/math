import FastLDMI.Audit.MutableLease.Loaded

/-! # The old cache is no longer needed by any successor

At a second descent only the returned book from the first descent is
passed. This also records the order of all edits in a complete duel. -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000

open Blocking.Route Blocking.Route.Pipe.Memo.Conveyor
open Control
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)
local notation "Bk" => CacheBook I X K
local notation "Fd" => ForkData I X K
local notation "Si" => Sides I
local notation "Pick" => Bk × Reply I K


def observe (ψ : I → I) : DuelLog I X K → Bk → Si → Bill I X K
  | .same a b,m,s =>
    let q := duelMachine w ψ (.same a b) m s
    ⟨q.value,q.cost,[]⟩
  | .proxy a b u v i j d,m,s =>
    let q := duelMachine w ψ (.proxy a b u v i j d) m s
    ⟨q.value,q.cost,[]⟩
  | .empty a b,m,s =>
    let q := duelMachine w ψ (.empty a b) m s
    ⟨q.value,q.cost,[]⟩
  | .flat a b u d,m,s =>
    let t := frame w b s u d m
    let r := sealMachine w ψ a b s t.value
    ⟨r.value,beginDuel+tokenRead 1+callWith 5+t.rest+callWith 5+r.cost+produce 2,t.edits⟩
  | .early a b f d,m,s =>
    let q := Ticket.fork m f
    let v := firstSides w ψ f s
    let t := observe ψ d (q.issue w).value v.value
    let y := liftMachine w ψ f t.value
    let r := sealMachine w ψ a b s y.value
    ⟨r.value,startFork+v.cost+t.rest+hasWon+callWith 3+y.cost+callWith 5+r.cost+produce 2,
      q :: t.edits⟩
  | .again a b f d n,m,s =>
    let q := Ticket.fork m f
    let v := firstSides w ψ f s
    let t := observe ψ d (q.issue w).value v.value
    let W := failureOf t.value
    let u := observe ψ n t.value.1 (f.second s W)
    let y := unwindMachine w f s W u.value
    let r := sealMachine w ψ a b s y.value
    ⟨r.value,startFork+v.cost+t.rest+hasWon+turnRight+u.rest+
      callWith 4+y.cost+callWith 5+r.cost+produce 2,q :: (t.edits ++ u.edits)⟩

end
end FastLDMI.Audit.MutableLease
