import FastLDMI.Execution.Control.Bid

/-! The second controller receives the same handles. Its only data-dependent test scans the right-hand report. The stamp lookup is clipped before issuance. -/

namespace FastLDMI.Steps.Arithmetic
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo Blocking.Route.Pipe.Spool
variable {I X K D : Type} [LinearOrder I] [Fintype I] [LinearOrder X] [Fintype X]
  [Field K] [DecidableEq K] {d : Arms.Dag.Order X} {q : Room d}

namespace Trigger
open Control

def poll (a : Lite.Layout I q) (w : Scalar.Zone I X K) (n : ℕ) (z : File D I K) :
    MM.Result (Output I (Mail X I K) (Marked D I K)) :=
  let g := charge (reportRun z.y.bits a.area.levels)
  let v := if g.value = false then (pause,(n,none))
    else
      let m := Mail.mk n none (w.stamp (min n w.dex.len))
        (Row.read a.area z.x) (Row.read a.area z.y)
      (Blocking.Route.Pipe.Spool.Pulse.mk (some m) none false,(n+1,none))
  ⟨some v,callWith 2+g.cost+localOps 12 4 18+2*arith1⟩

omit [Fintype X] in
theorem report_issued (a : Lite.Layout I q) (o : Arms.Dag.Order I) (b : Bid D I K) :
    charge (reportRun (issue a o b).value.y.bits a.area.levels) =
      (Row.ofRow a.area (expose a (issue a o b).value).y).bits.test a.area.levels := by
  rw [restore (report_exact _ _).1,issued]
  simp only [issue,store_exact,Row.pack_eq a.valid]

theorem read_bid (a : Lite.Layout I q) (w : Scalar.Zone I X K) (e : w.live = a.area.live)
    (s : Marked D I K) (z : File D I K) :
    (startBids a w e D).read s (expose a z) =
      ⟨(s.1,some (expose a z)),localOps 2 0 4⟩ := rfl

theorem poll_exact (a : Lite.Layout I q) (w : Scalar.Zone I X K) (e : w.live = a.area.live)
    (o : Arms.Dag.Order I) (n : ℕ) (b : Bid D I K) :
    poll a w n (issue a o b).value =
      (startBids a w e D).look (n,some (expose a (issue a o b).value)) := by
  change _ = offerTest a w (n,some (expose a (issue a o b).value))
  simp only [poll,report_issued,offerTest]
  rfl

end Trigger

end FastLDMI.Steps.Arithmetic
