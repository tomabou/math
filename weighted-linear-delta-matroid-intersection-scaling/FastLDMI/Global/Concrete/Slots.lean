import FastLDMI.Blocking.Pipe.Tier.LitePerform

/-! # Physical initialization of the sparse replay -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
namespace Supplied
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {q : Room w.plan.slot}
    {L : Finset I} {μ : List X} {hs : List (Finset I)}

/-- Pull the precomputed key, row handles and mask tables from a prepared stage.
The desk contents are pointers into the same record as the book. The directory
work is performed again at each trial. -/
def unlock (q : Room w.plan.slot) (v : Seed I X K) : Result (Locker q I K) :=
  let b := v.book.1
  let t := tape v.desk.1.2
  let r := Registry.create q b.key t.listed
  ⟨⟨r.value,b.used,b.val,t.spare,0⟩,callWith 3+r.cost+localOps 8 0 5⟩

def load (w : Zone I X K) (q : Room w.plan.slot) (v : Seed I X K) :
    Result (Station q I K) :=
  let u := unlock (w:=w) q v
  ⟨⟨.idle (view w.H w.plan.base),u.value,∅,v.book.2,[]⟩,
    callWith 3+u.cost+localOps 6 0 7+w.H.card*(readNode 2+test1+fetch1+store1+pass1)⟩

omit [DecidableEq K] [Fintype I] in
theorem load_ok (q : Room w.plan.slot) (μ : List X) :
    load w q (Seed.expected w μ) = Station.start w q μ := rfl

def install (w : Zone I X K) (q : Room w.plan.slot) (v : Seed I X K) :=
  let clear := w.dex.len*(readNode 2+test1+8*fetch1+8*store1+pass1)
  let stock := w.dia.len*(test1+store1+arith1+pass1)
  let states := (Sensor.start q w.H w.plan.base K).cost + (load w q v).cost
  localOps 24 4 48+5*callWith 4+clear+stock+states

omit [DecidableEq K] [Fintype I] in
theorem install_ok (q : Room w.plan.slot) (μ : List X) :
    install w q (Seed.expected w μ) = Station.installCost w q μ := rfl

/-- For an input with enough installed stages this is the complete start
operation. Missing records give no execution. The list cursor advances once
per slab in the same visit as the stage enumeration. -/
def start (w : Zone I X K) {q : Room w.plan.slot} (μ : List X) :
    {L : Finset I} → {hs : List (Finset I)} → (v : TrackList w q L hs) →
    List (Seed I X K) → Option (Result (Station.train w μ v).State)
  | _,_,.last _ _,_ =>
    let d := enumerate w.plan.row w.sources
    some ⟨(none,()),test1 + callWith 2 + d.cost + formNode 4 + produce 2⟩
  | _,_,.next _ _,[] => none
  | L,H::_,.next _ v,e::es =>
    let m := (w.atLive L).slab H
    let o := enumerate w.plan.row H
    let a := Sensor.start q H w.plan.base K
    let d := load m q e
    (start w μ v es).map fun t => ⟨(none,a.value,none,none,d.value,none,none,t.value),
      install m q e + callWith 2 + o.cost + callWith 4 + t.cost + localOps 8 1 20⟩

theorem start_ok (v : TrackList w q L hs) (μ : List X) :
    start w μ v (expectedLine w μ L hs) = some (Station.trainStart w μ v) := by
  induction v with
  | last => rfl
  | next b v ih =>
    rw [expectedLine,start,ih]
    rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
