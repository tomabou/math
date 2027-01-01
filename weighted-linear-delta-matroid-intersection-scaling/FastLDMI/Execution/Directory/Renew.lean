import FastLDMI.Execution.Directory.Reset

/-! # A stored edit counter replaces both list-length queries -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

/-- The two lists in the directory need no stored lengths. The one
additional integer is the number of updates since the last reset. -/
structure Current (X : Type) where
  data : Directory X
  edits : ℕ

def Good (c : Current X) := c.edits = c.data.age

def initial (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) (s : Scratch X) :
    Evaluation (Current X) :=
  let a := start d σ Z s
  ⟨⟨a.value,0⟩,a.events⟩

theorem initial_ok (d : Arms.Dag.Order X) (σ : X → X) (Z : Finset X) (s : Scratch X) :
    let c := initial d σ Z s
    Good c.value ∧ c.value.data = (Directory.start d σ Z).value ∧
      c.events.length = (Directory.start d σ Z).cost := by
  have a := start_exact d σ Z s
  exact ⟨by simp only [Good,initial,a.1]; rfl,a⟩

def renew (q : Room d) (c : Current X) (s : Workspace X) :
    Evaluation (Current X) :=
  if c.edits < q.interval then ⟨c,[.load,.compare,.load,.store,.jump]⟩
  else
    let t := reset d c.data s
    ⟨⟨t.value,0⟩,[.load,.compare,.load,.load,.store,.store,.jump] ++ t.events ++ send⟩

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

