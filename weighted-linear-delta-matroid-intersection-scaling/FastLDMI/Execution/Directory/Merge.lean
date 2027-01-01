import FastLDMI.Execution.Directory.Control

/-! # Two in-place loops implement a class merge -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def merge (r : Directory X) (a b : X) : Evaluation (Directory X) :=
  let x := access r a
  let y := access r b
  let ls := y.value :: r.classes
  let f := rewriteAll x.value y.value ls r.remap
  let g := rewriteAll x.value y.value r.points r.values
  ⟨{r with classes := ls, remap := f.value, values := g.value},
    unpack ++ x.events ++ y.events ++ cell ++ transfer ++ f.events ++ transfer ++
    g.events ++ pack⟩

theorem merge_exact (r : Directory X) (a b : X) :
    (merge r a b).Emits (r.merge a b).value (r.merge a b).cost := by
  have x := access_spec r a
  have y := access_spec r b
  have f := rewriteAll_ok (r.key a) (r.key b) (r.key b :: r.classes) r.remap
  have g := rewriteAll_ok (r.key a) (r.key b) r.points r.values
  simp only [merge,Evaluation.Emits,x.1,y.1,x.2,y.2,f.1,f.2,g.1,g.2,
    List.length_append,unpack_length,pack_length,cell_length,transfer_length]
  refine ⟨rfl,?_⟩
  unfold Directory.merge
  dsimp only
  omega

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

