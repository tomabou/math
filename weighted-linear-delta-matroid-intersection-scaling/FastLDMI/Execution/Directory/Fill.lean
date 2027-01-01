import FastLDMI.Execution.Directory.Control

/-! # Filling fresh directory storage over arbitrary previous contents -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

variable {A : Type}

def fill (f : X → A) : List X → (X → A) → Evaluation (X → A)
  | [],old => ⟨old,[.compare]⟩
  | i::is,old =>
    let t := fill f is (Function.update old i (f i))
    ⟨t.value,[.compare,.store,.index] ++ t.events⟩

theorem fill_value (f : X → A) (l : List X) (old : X → A) (j : X) :
    (fill f l old).value j = if j ∈ l then f j else old j := by
  induction l generalizing old with
  | nil => simp [fill]
  | cons i l h =>
    by_cases e : j = i
    · subst j
      simp [fill,h]
    simp [fill,h,e]

theorem fill_cost (f : X → A) (l : List X) (old : X → A) :
    (fill f l old).events.length = 1+l.length*3 := by
  induction l generalizing old with
  | nil => rfl
  | cons i l h =>
    simp only [fill,List.length_append,List.length_cons,List.length_nil,h]
    omega

theorem fill_exact (d : Arms.Dag.Order X) (f old : X → A) :
    (fill f d.axis.indices old).Emits f (1+d.axis.len*3) := by
  refine ⟨?_,fill_cost ..⟩
  funext i
  rw [fill_value,if_pos (d.axis.contains _)]

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

