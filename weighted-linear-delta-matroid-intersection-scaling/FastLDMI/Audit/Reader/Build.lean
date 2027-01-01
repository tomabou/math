import FastLDMI.Audit.Reader.Start

/-! The circuit parser receives the same ordered slabs, installed row
and copy maps and tagged address lists as the preceding trial. The
room descriptor has two scalar fields. Its bounds are proofs only. -/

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

def Visit.room (x : Visit v h short s) :=
  let t := relay .term x.start.val.shape.term
  let l := relay .levels x.start.val.shape.levels
  let o := slotRoom h short
  let p : Lite.Room (Bank.order (Fintype.card (Index d)) (Fuel.store d.capacity)) :=
    ⟨t.val,l.val,o.positive,o.covers,o.short,o.sorted⟩
  Straight.mk p (t.text ++ l.text)

theorem Visit.room_value (x : Visit v h short s) :
    x.room.val = slotRoom h short ∧
    x.room.val.term = (rowRoom h short).term ∧
    x.room.val.interval = (rowRoom h short).interval := ⟨rfl,rfl,rfl⟩

theorem Visit.room_time (x : Visit v h short s) (b : Stage → ℕ) :
    clock b x.room.text = 4 := by simp [Visit.room,relay,clock,actual]

def build := invoke .build [.tags,.zone,.room,.masks,.labels,.strip] [.chart]

def Visit.parser (x : Visit v h short s) : Straight (Result (TicketChart d D K)) :=
  let r := x.start.val
  let w := board r.input r.kit
  let a := tags d K
  let hs := read .masks r.kit.masks
  let xs := read .labels r.resident.labels
  let ys := read .strip r.resident.strip
  let k := Wire.Tagged.direct a.val w.val x.room.val hs.val xs.val ys.val
  ⟨k,w.text ++ a.text ++ x.room.text ++ hs.text ++ xs.text ++ ys.text ++ build⟩

theorem Visit.parser_calls (x : Visit v h short s) :
    calls x.parser.text = [.build] := by
  simp only [Visit.parser,calls_append,board_calls]
  rfl

theorem Visit.parser_time (x : Visit v h short s) (b : Stage → ℕ) :
    clock b x.parser.text = b .build + 61 := by
  have t : clock b (tags d K).text = 5 := by simp [tags,relay,clock,actual]
  have g (i : Slot) : clock b [.get i] = 1 := rfl
  simp only [Visit.parser,build,read,clock_append,board_time,t,x.room_time,g,invoke_time,
    List.length_cons,List.length_nil,callWith,returnArgs,fields,sendArgs,fetch1,pass1,store1]
  omega

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
