import FastLDMI.Execution.Directory.Fill

/-! # Resetting membership bits by individual writes -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def clear : List X → Finset X → Evaluation (Finset X)
  | [],a => ⟨a,[.compare]⟩
  | i::is,a =>
    let t := clear is (a.erase i)
    ⟨t.value,[.compare,.store,.index] ++ t.events⟩

theorem clear_value (l : List X) (old : Finset X) (j : X) :
    j ∈ (clear l old).value ↔ j ∈ old ∧ j ∉ l := by
  induction l generalizing old with
  | nil => simp [clear]
  | cons i l h =>
    simp only [clear,h,Finset.mem_erase,List.mem_cons,not_or]
    tauto

theorem clear_cost (l : List X) (old : Finset X) :
    (clear l old).events.length = 1+l.length*3 := by
  induction l generalizing old with
  | nil => rfl
  | cons i l h =>
    simp only [clear,List.length_append,List.length_cons,List.length_nil,h]
    omega

theorem clear_exact (d : Arms.Dag.Order X) (old : Finset X) :
    (clear d.axis.indices old).Emits ∅ (1+d.axis.len*3) := by
  refine ⟨?_,clear_cost ..⟩
  ext i
  simp [clear_value,d.axis.contains]

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

