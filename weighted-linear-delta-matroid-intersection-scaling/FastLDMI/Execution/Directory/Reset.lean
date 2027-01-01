import FastLDMI.Execution.Directory.Flatten

/-! # The reset reads the key array just computed by flattening -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

structure Workspace (X : Type) where
  fresh : Scratch X
  buffer : X → X

def handoff : List Steps.Event := [.load,.load,.load,.store,.store,.jump]
def send : List Steps.Event := [.load,.store,.jump]

def reset (d : Arms.Dag.Order X) (r : Directory X) (s : Workspace X) :
    Evaluation (Directory X) :=
  let a := flatten r d.axis.indices s.buffer
  let j := start d a.value r.listed s.fresh
  ⟨j.value,unpack ++ a.events ++ handoff ++ j.events ++ send⟩

theorem reset_exact (d : Arms.Dag.Order X) (r : Directory X) (s : Workspace X) :
    (reset d r s).Emits (Directory.reset d r).value (Directory.reset d r).cost := by
  have a := flatten_exact d r s.buffer
  have j := start_exact d r.key r.listed s.fresh
  simp only [reset,Evaluation.Emits,List.length_append,a.1,a.2,j.1,j.2]
  refine ⟨rfl,?_⟩
  let c := (Directory.start d r.key r.listed).cost
  let v := d.axis.len*8
  change 8+(1+v)+6+c+3 = 8+v+7+c+3
  omega

theorem reset_fresh (d : Arms.Dag.Order X) (r : Directory X) (s : Workspace X) :
    (reset d r s).value.age = 0 := by
  rw [(reset_exact d r s).1]
  rfl

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

