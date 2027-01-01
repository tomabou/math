import FastLDMI.Execution.Directory.Fill

/-! # Posting names by single-cell bucket insertions -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def post (σ : X → X) (Z : Finset X) :
    List X → (X → List X) → Evaluation (X → List X)
  | [],f => ⟨f,[.compare]⟩
  | i::is,f =>
    let live := decide (i ∈ Z)
    let j := σ i
    let xs := f j
    let l := i::xs
    let g := Function.update f j (if live then l else xs)
    let u := post σ Z is g
    ⟨u.value,[.compare,.load,.load,.load,.load,.allocate,.store,.store,.branch,
      .store,.index,.store,.jump] ++ u.events⟩

theorem post_ok (σ : X → X) (Z : Finset X) (l : List X) (f : X → List X) :
    (post σ Z l f).Emits (l.foldl (push σ Z) f) (1+l.length*13) := by
  induction l generalizing f with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is h =>
    have g : Function.update f (σ i) (if decide (i ∈ Z) then i::f (σ i) else f (σ i)) =
        push σ Z f i := by
      by_cases e : i ∈ Z <;> simp [e,push]
    obtain ⟨u,v⟩ := h (push σ Z f i)
    rw [post]
    rw [g]
    refine ⟨u,?_⟩
    simp only [v,List.length_append,List.length_cons,List.length_nil]
    omega

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

