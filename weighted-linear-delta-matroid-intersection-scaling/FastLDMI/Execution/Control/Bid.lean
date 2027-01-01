import FastLDMI.Execution.Control.Pack
import FastLDMI.Blocking.Pipe.Tier.LitePackedBid

/-! The first controller issues a token and two immutable row handles. Both rows are packed once before delivery. The external bid is their read interface. -/

namespace FastLDMI.Steps.Arithmetic
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Spool
variable {I X K D : Type} [LinearOrder I] [Fintype I] [LinearOrder X] [Fintype X]
  [Field K] [DecidableEq K] {d : Arms.Dag.Order X} {q : Room d}

namespace Trigger
open Control

structure File (D I K : Type) where
  token : D
  x : Lite.Row I K
  y : Lite.Row I K

def issue (a : Lite.Layout I q) (o : Arms.Dag.Order I) (b : Bid D I K) :
    MM.Result (File D I K) :=
  let x := store o a.area b.x
  let y := store o a.area b.y
  ⟨⟨b.token,x.value,y.value⟩,localOps 7 3 16 + 2*callWith 3 + x.cost + y.cost⟩

def expose (a : Lite.Layout I q) (z : File D I K) : Bid D I K :=
  ⟨z.token,Row.read a.area z.x,Row.read a.area z.y⟩

omit [Fintype X] in
theorem issued (a : Lite.Layout I q) (o : Arms.Dag.Order I) (b : Bid D I K) :
    expose a (issue a o b).value = b := by
  simp only [expose,issue,store_exact,Row.pack_eq a.valid,Row.read_ok a.valid]

def send (a : Lite.Layout I q) (z : MM.Result (File D I K)) :
    MM.Result (Output I (Bid D I K) (Option (Bid D I K))) :=
  ⟨some (⟨some (expose a z.value),none,true⟩,none),z.cost⟩

theorem issue_exact (a : Lite.Layout I q) (o : Arms.Dag.Order I) (b : Bid D I K) :
    send a (issue a o b) = (bidsMeter D a o).look (some b) := by
  change _ = dispatchBid a o (some b)
  simp only [send,expose,issue,store_exact,dispatchBid]

end Trigger

end FastLDMI.Steps.Arithmetic
