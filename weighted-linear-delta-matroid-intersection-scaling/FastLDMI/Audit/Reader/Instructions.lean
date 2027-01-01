import FastLDMI.Blocking.Pipe.Tier.PrimePeriod

/-! Scalar instructions in the public wrapper. A name represents one
number, one reference or one statically bound entry point. A projected
array field is a reference. `body` is the only instruction that need
not cost one. The four possible bodies are fixed by the run below. -/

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

inductive Stage
  | install | search | build | decode

inductive Slot
  | capacity | side | levels | trail | fuel | term | spare | block | serial | slots
  | shape | source | live | ordinary | color | labels | data | diag | face
  | kit | service | trial | strip | request | tables
  | codes | ord | masks | rowOrder | slotOrder | empty | machine | copies
  | numbers | ports | zeros | resident | flag | stamp | zone | room | tags
  | blank | delayed | chart | buffer | aperture | display | choice | colors

inductive Op
  | get (key : Slot)
  | put (key : Slot)
  | literal (n : ℕ)
  | add | multiply
  | send (key : Slot)
  | enter (k : Stage)
  | body (k : Stage)
  | resume (k : Stage)
  | done

abbrev Code := List Op

def actual (b : Stage → ℕ) : Op → ℕ
  | .body i => b i
  | _ => 1

def clock (b : Stage → ℕ) (l : Code) := (l.map (actual b)).sum

def calls (l : Code) := l.filterMap fun t => match t with
  | .body i => some i
  | _ => none

theorem clock_append (b : Stage → ℕ) (p q : Code) :
    clock b (p ++ q) = clock b p + clock b q := by simp [clock]

theorem calls_append (p q : Code) :
    calls (p ++ q) = calls p ++ calls q := by simp [calls]

def inputs (args : List Slot) : Code :=
  args.flatMap fun a => [.get a,.send a]

def invoke (t : Stage) (args outs : List Slot) : Code :=
  inputs args ++ [.enter t,.body t,.resume t] ++ outs.map .put

theorem inputs_length (args : List Slot) (b : Stage → ℕ) :
    clock b (inputs args) = args.length*2 := by
  induction args with
  | nil => rfl
  | cons x l ih =>
    rw [show inputs (x::l) = [.get x,.send x] ++ inputs l from rfl,
      clock_append,ih,List.length_cons]
    change 2+_ = _
    omega

theorem outs_length (outs : List Slot) (b : Stage → ℕ) :
    clock b (outs.map .put) = outs.length := by
  induction outs with
  | nil => rfl
  | cons x l ih =>
    rw [show (x::l).map Op.put = [.put x] ++ l.map Op.put from rfl,
      clock_append,ih,List.length_cons]
    exact Nat.add_comm 1 _

theorem invoke_time (b : Stage → ℕ) (t : Stage) (args outs : List Slot) :
    clock b (invoke t args outs) = callWith args.length + b t + returnArgs outs.length := by
  rw [invoke,clock_append,clock_append,inputs_length,outs_length]
  have e : clock b [.enter t,.body t,.resume t] = 1+(b t+(1+0)) := rfl
  rw [e]
  unfold callWith fields sendArgs returnArgs fetch1 pass1 store1
  omega

end BandInput.Swift.Wrapper
end
end FastLDMI.Blocking.Tree
