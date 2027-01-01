import FastLDMI.Execution.Directory.Clear
import FastLDMI.Execution.Directory.Build

/-! # The three auxiliary arrays and the initial index are actually filled -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

structure Scratch (X : Type) where
  index : X → List X
  marked : Finset X
  values : X → X
  remap : X → X

def pass3 : List Steps.Event := [.load,.load,.load,.store,.store,.store,.jump]
def beginArray : List Steps.Event := [.allocate,.literal,.store,.jump]

def start (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) (s : Scratch X) :
    Evaluation (Directory X) :=
  let a := buildIndex d σ Z s.index
  let m := clear d.axis.indices s.marked
  let f := fill id d.axis.indices s.values
  let g := fill id d.axis.indices s.remap
  ⟨⟨σ,a.value,Z,[],m.value,f.value,[],g.value⟩,
    pass3 ++ a.events ++ beginArray ++ m.events ++ beginArray ++ f.events ++
    beginArray ++ g.events ++ pack⟩

theorem start_exact (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) (s : Scratch X) :
    (start d σ Z s).Emits (Directory.start d σ Z).value (Directory.start d σ Z).cost := by
  have a := buildIndex_ok d σ Z s.index
  have m := clear_exact d s.marked
  have f := fill_exact d id s.values
  have g := fill_exact d id s.remap
  simp only [start,Evaluation.Emits,List.length_append,a.1,m.1,f.1,g.1,a.2,m.2,f.2,g.2]
  refine ⟨rfl,?_⟩
  let c := (build d σ Z).cost
  let v := d.axis.len*3
  change 7+c+4+(1+v)+4+(1+v)+4+(1+v)+17 = 7+c+3*(5+v)+17
  omega

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

