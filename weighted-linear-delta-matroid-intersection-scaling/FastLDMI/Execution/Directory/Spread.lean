import FastLDMI.Execution.Directory.Probe

/-! # One pass over stored keys with exactly one write at each visit -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def rewriteKeys (a b : X) : List X → (X → X) → Evaluation (X → X)
  | [],f => ⟨f,[.tag]⟩
  | i::l,f =>
    let v := f i
    let updated := Function.update f i (if v = b then a else v)
    let k := rewriteKeys a b l updated
    ⟨k.value,[.tag,.load,.load,.load,.compare,.branch,.store,.jump] ++ k.events⟩

theorem rewriteKeys_ok (a b : X) (l : List X) (f : X → X) :
    (rewriteKeys a b l f).Emits (spread a b l f) (1+l.length*8) := by
  induction l generalizing f with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l h =>
    obtain ⟨u,v⟩ := h (bump a b f i)
    refine ⟨u,?_⟩
    change ([Steps.Event.tag,.load,.load,.load,.compare,.branch,.store,.jump] ++ (rewriteKeys a b l (bump a b f i)).events).length = _
    rw [List.length_append,v,List.length_cons]
    simp only [List.length_cons,List.length_nil]
    omega

def rewriteAll (a b : X) (l : List X) (f : X → X) : Evaluation (X → X) :=
  let k := rewriteKeys a b l f
  ⟨k.value,[.load,.load,.load,.load,.store,.store,.store,.store,.jump] ++
    k.events ++ [.load,.store,.jump]⟩

theorem rewriteAll_ok (a b : X) (l : List X) (f : X → X) :
    (rewriteAll a b l f).Emits (spread a b l f) (replaceCost l.length) := by
  refine ⟨(rewriteKeys_ok ..).1,?_⟩
  simp only [rewriteAll,replaceCost,List.length_append,List.length_cons,List.length_nil,
    (rewriteKeys_ok a b l f).2]
  change 9 + (1+l.length*8) + 3 = 13+l.length*8
  omega

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

