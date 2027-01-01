import FastLDMI.Blocking.Pipe.Series.Issue

/-! # The extraction routine reads only a returned value and its caller pays for the search -/

namespace FastLDMI
open LDMI Blocking Blocking.Tree
open Blocking.Route Blocking.Route.Pipe Blocking.Route.Pipe.Memo
open Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset Micro Arms.Dag
open MM (Result Bound tabulate)
open Control
noncomputable section
namespace Pairing
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Power
open Blocking.Tree.BandInput

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3200
set_option maxHeartbeats 280000

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}

variable (z : BandInput d V W D K)

def readAnswer (w : BandInput.Prepared d D K)
    (p : Resolution (Ticket D d.capacity) (Index d) K) :=
  let y := Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.pack z.table.pending
  let m := lengthRun z.table.pending
  let r := RestorePlan.action (numericOrder d.capacity) (m.value+1) z.raw w.ordinary p
  MM.Result.mk r.value
    (fields 2+2*callWith 1+y.cost+m.cost+arith1+2*fetch1+callWith 5+r.cost+produce 1)

theorem read_eq (w : BandInput.Prepared d D K) (p : SearchResult d D K) :
    readAnswer z w p.value.2 = z.extract w p := rfl

def period (x : Curve.Schedule) (h : Curve.Balanced d) (p : SearchResult d D K) :
    MM.Result (BandInput.Reply d D K) :=
  let y := z.enter x h
  let m := z.deliveries x p
  let r := readAnswer z y.value p.value.2
  ⟨⟨y.value.cache,y.value.pages,y.value.live,p.value.2.colors,r.value⟩,
    callWith 3+y.cost+callWith 12+p.cost+callWith 3+m.cost+callWith 3+r.cost+
      fields 5+produce 5⟩

theorem period_eq (x : Curve.Schedule) (h : Curve.Balanced d) (p : SearchResult d D K) :
    period z x h p = z.issue x h p := rfl

end Pairing
end
end FastLDMI
