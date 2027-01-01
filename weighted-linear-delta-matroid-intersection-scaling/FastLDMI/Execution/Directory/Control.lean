import FastLDMI.Execution.Directory.Spread

/-! # Fixed-arity directory operations and transfers -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def access (r : Directory X) (x : X) : Evaluation X :=
  let p := r.base x
  let i := decide (x ∈ r.written)
  ⟨if i then r.values x else r.remap p,
    [.load,.load,.store,.store,.jump,.load,.load,.branch,.load]⟩

theorem access_spec (r : Directory X) (x : X) :
    (access r x).Emits (r.key x) (3*fetch1+test1+callWith 2) :=
  ⟨(lookup_ok r x).1,rfl⟩

def unpack : List Steps.Event := [.load,.load,.load,.load,.load,.load,.load,.load]

def pack : List Steps.Event :=
  [.load,.load,.load,.load,.load,.load,.load,.load,
   .store,.store,.store,.store,.store,.store,.store,.store,.jump]

def cell : List Steps.Event := [.load,.load,.store,.store,.jump]

def transfer : List Steps.Event :=
  [.load,.load,.load,.load,.store,.store,.store,.store,.jump]

theorem unpack_length : unpack.length = fields 8 := rfl
theorem pack_length : pack.length = produce 8 := rfl
theorem cell_length : cell.length = produce 2 := rfl
theorem transfer_length : transfer.length = callWith 4 := rfl

def admit (r : Directory X) (x : X) (p : Bool) : Evaluation (Directory X) :=
  let listed := if p then insert x r.listed else r.listed
  let written := insert x r.written
  let values := Function.update r.values x x
  ⟨{r with listed, written, values, points := x::r.points},
    unpack ++ [.branch,.store,.store,.store] ++ cell ++ pack⟩

theorem admit_exact (r : Directory X) (x : X) (p : Bool) :
    (admit r x p).Emits (r.admit x p).value (r.admit x p).cost := ⟨rfl,rfl⟩

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

