import FastLDMI.Execution.Directory.Index

/-! # Building the inverse lists from stale storage -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def buildIndex (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) (old : X → List X) :=
  let b := fill (fun _ => []) d.axis.indices old
  let g := post σ Z d.axis.indices b.value
  Evaluation.mk g.value
    ([.allocate,.literal,.literal,.load,.store,.store,.store,.jump] ++ b.events ++
     [.load,.load,.load,.load,.store,.store,.store,.jump] ++ g.events ++ [.load,.store,.jump])

theorem buildIndex_ok (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) (old : X → List X) :
    (buildIndex d σ Z old).Emits (build d σ Z).value (build d σ Z).cost := by
  have a := fill_exact d (fun _ => []) old
  have w := post_ok σ Z d.axis.indices (fun _ => [])
  simp only [buildIndex,Evaluation.Emits,List.length_append,List.length_cons,List.length_nil,
    a.1,a.2,w.1,w.2]
  refine ⟨rfl,?_⟩
  change 8+(1+d.axis.len*3)+8+(1+d.axis.len*13)+3 = 21+d.axis.len*16
  omega

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

