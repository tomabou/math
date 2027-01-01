import FastLDMI.Audit.Reader.Board

/-! Straight-line call protocol for the installer and adaptive search.
The first procedure takes the six-field face and a shape header by
reference. The second takes those two references, the installed kit
and the service. Its two CPU returns are a decision and a strip.
The simultaneous service keeps its own table reference. -/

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

/-- The explanatory names of the returned handles. Neither a cost
nor the proof-level annotations on the retained addresses are read. -/
structure Pending (d : Curve.Sizes) (D K : Type) where
  shape : Header
  input : Face d D K
  kit : Loaded d K
  resident : ResidentStore d D K
  numeric : Tables d K

def install := invoke .install [.face,.shape] [.kit]

def search := invoke .search [.face,.shape,.kit,.service] [.request,.strip,.tables]

def Visit.start (x : Visit v h short s) : Straight (Pending d D K) :=
  let a := header d
  let f := snapshot v
  let k := f.val.load
  ⟨⟨a.val,f.val,k.value,x.kept,x.tables⟩,a.text ++ f.text ++ install ++ search⟩

theorem Visit.start_trial (x : Visit v h short s) :
    let p := x.start.val
    p.input.beginTrial p.kit h short (p.input.port h short s) x.answer p.numeric ∧
      p.resident.Represents p.input x.answer := ⟨x.trial,x.retained⟩

theorem Visit.start_calls (x : Visit v h short s) :
    calls x.start.text = [.install,.search] := by
  simp only [Visit.start,calls_append,header_calls,snapshot_calls]
  rfl

theorem Visit.start_time (x : Visit v h short s) (b : Stage → ℕ) :
    clock b x.start.text = b .install + b .search + 58 := by
  simp only [Visit.start,install,search,clock_append,header_time,snapshot_time,invoke_time,
    List.length_cons,List.length_nil,callWith,returnArgs,fields,sendArgs,fetch1,pass1,store1]
  omega

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
