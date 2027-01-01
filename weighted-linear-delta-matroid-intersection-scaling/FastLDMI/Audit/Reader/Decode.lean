import FastLDMI.Audit.Reader.Build

/-! The decoder gets the two references of the current service, the
shared room, the face and the chart returned by the parser. The last
three writes expose the public decision and the two decoded fields. -/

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

def decode := invoke .decode [.face,.room,.buffer,.aperture,.chart] [.display]

def Visit.reader (x : Visit v h short s) : Straight (Result (Display d D K)) :=
  let bf := read .buffer s.buffer
  let ap := read .aperture s.aperture
  let t := x.start.val.input.readout h short bf.val ap.val x.parser.val.value
  ⟨t,bf.text ++ ap.text ++ decode⟩

theorem Visit.reader_time (x : Visit v h short s) (b : Stage → ℕ) :
    clock b x.reader.text = b .decode + 15 := by
  have g (i : Slot) : clock b [.get i] = 1 := rfl
  simp only [Visit.reader,decode,read,clock_append,g,invoke_time,
    List.length_cons,List.length_nil,callWith,returnArgs,fields,sendArgs,fetch1,pass1,store1]
  omega

theorem Visit.reader_calls (x : Visit v h short s) :
    calls x.reader.text = [.decode] := rfl

def Visit.close (x : Visit v h short s) : Straight (Solution d D K) :=
  let q := relay .request x.start.val.resident.decision
  let c := relay .choice x.reader.val.value.choice
  let r := relay .colors x.reader.val.value.color
  ⟨⟨q.val,c.val,r.val⟩,q.text ++ c.text ++ r.text ++ [.done]⟩

theorem Visit.close_time (x : Visit v h short s) (b : Stage → ℕ) :
    clock b x.close.text = produce 3 := by
  simp only [Visit.close,relay]
  rfl

theorem Visit.close_calls (x : Visit v h short s) :
    calls x.close.text = [] := rfl

/-- The suffix has no dispatch of its own except for the two measured
services. The table and chart handles above name prior call results. -/
def Visit.suffix (x : Visit v h short s) :=
  x.parser.text ++ x.reader.text ++ x.close.text

theorem Visit.suffix_time (x : Visit v h short s) (b : Stage → ℕ) :
    clock b x.suffix = b .build + b .decode + 83 := by
  rw [Visit.suffix,clock_append,clock_append,x.parser_time,x.reader_time,x.close_time]
  unfold produce fields returnArgs fetch1 store1 pass1
  omega

theorem Visit.suffix_calls (x : Visit v h short s) :
    calls x.suffix = [.build,.decode] := by
  rw [Visit.suffix,calls_append,calls_append,x.parser_calls,x.reader_calls,x.close_calls]
  rfl

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
