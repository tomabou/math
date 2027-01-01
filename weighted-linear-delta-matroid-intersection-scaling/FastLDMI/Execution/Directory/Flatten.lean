import FastLDMI.Execution.Directory.Start

/-! # Materializing the current key function in a separate table -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def flatten (r : Directory X) : List X → (X → X) → Evaluation (X → X)
  | [],old => ⟨old,[.compare]⟩
  | i::is,old =>
    let original := r.base i
    let bit := decide (i ∈ r.written)
    let key := if bit then r.values i else r.remap original
    let t := flatten r is (Function.update old i key)
    ⟨t.value,[.compare,.load,.load,.load,.branch,.load,.store,.index] ++ t.events⟩

theorem flatten_value (r : Directory X) (l : List X) (old : X → X) (j : X) :
    (flatten r l old).value j = if j ∈ l then r.key j else old j := by
  induction l generalizing old with
  | nil => simp [flatten]
  | cons i l h =>
    by_cases e : j = i
    · subst j
      simp [flatten,h,Directory.key]
    simp [flatten,h,e]

theorem flatten_cost (r : Directory X) (l : List X) (old : X → X) :
    (flatten r l old).events.length = 1+l.length*8 := by
  induction l generalizing old with
  | nil => rfl
  | cons i l h =>
    simp only [flatten,List.length_append,List.length_cons,List.length_nil,h]
    omega

theorem flatten_exact (d : Arms.Dag.Order X) (r : Directory X) (old : X → X) :
    (flatten r d.axis.indices old).Emits r.key (1+d.axis.len*8) := by
  refine ⟨?_,flatten_cost ..⟩
  funext i
  rw [flatten_value,if_pos (d.axis.contains _)]

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

