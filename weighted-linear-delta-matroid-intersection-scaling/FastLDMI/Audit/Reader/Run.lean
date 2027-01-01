import FastLDMI.Audit.Reader.Decode

/-! The four nested durations are taken only from the concrete calls.
The charge for tables from the numerical service is returned separately,
as in the enclosing period. Neither the trace nor a clock is a parameter
of the reader. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result)
open Control Numeric Numeric.Power
noncomputable section

namespace BandInput.Swift.Wrapper
open Lite Wire.Tagged

set_option synthInstance.maxSize 2600

variable {V W D K : Type} [Field K] [DecidableEq K] {d : Curve.Sizes}
    {z : BandInput d V W D K} {y : Prepared d D K}
    {v : Face d D K} {h : Curve.Balanced d} {short : d.levels*d.levels ≤ d.side}
    {s : Numeric.Service d.capacity V W K} {n : ℕ}

namespace Visit

variable (x : Visit v h short s)

def nested : Stage → ℕ
  | .install => x.start.val.input.load.cost
  | .search => x.answer.cost
  | .build => x.parser.val.cost
  | .decode => x.reader.val.cost

def text := x.start.text ++ x.suffix

def run : Result (Solution d D K) := ⟨x.close.val,clock x.nested x.text⟩

def billed := x.kept.emitLoaded v v.load h short s

theorem ordered : calls x.text = [.install,.search,.build,.decode] := by
  rw [text,calls_append,x.start_calls,x.suffix_calls]
  rfl

theorem retained_value : x.run.value = x.billed.value := rfl

theorem retained_time : x.billed.cost =
    x.nested .search + x.nested .install + 60 + x.nested .build + x.nested .decode + 200 := by
  change x.kept.cpu + v.load.cost + 60 + x.parser.val.cost + x.reader.val.cost + 200 =
    x.answer.cost + v.load.cost + 60 + x.parser.val.cost + x.reader.val.cost + 200
  rw [x.retained.2.2.2]

theorem direct_clock :
    x.run.cost = clock x.nested x.start.text + clock x.nested x.suffix := by
  exact clock_append ..

theorem headroom :
    clock x.nested x.start.text < x.answer.cost + v.load.cost + 60 := by
  rw [x.start_time]
  change v.load.cost + x.answer.cost + 58 < _
  omega

theorem suffix_room :
    clock x.nested x.suffix < x.parser.val.cost + x.reader.val.cost + 200 := by
  rw [x.suffix_time]
  change x.parser.val.cost + x.reader.val.cost + 83 < _
  omega

theorem cheaper : x.run.cost < x.billed.cost := by
  rw [x.direct_clock,x.start_time,x.suffix_time,x.retained_time]
  omega

theorem numeric : x.start.val.numeric = x.tables := rfl

end Visit

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
