import FastLDMI.Execution.Directory.Points

/-! # Inspect at most the requested number of cells, without creating a sublist -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def frontCells (r : Directory X) (a : X) :
    ℕ → List X → Option X → Evaluation (Option X)
  | 0,_,z => ⟨z,[.compare,.tag]⟩
  | _+1,[],z => ⟨z,[.compare,.tag]⟩
  | k+1,i::is,z =>
    let v := vote r a i z
    let tail := frontCells r a k is v.value
    ⟨tail.value,[.compare,.tag,.load,.load,.index,.store] ++ v.events ++
      [.load,.store,.store,.jump,.jump] ++ tail.events⟩

theorem prefix_ok (r : Directory X) (a : X) (k : ℕ) (l : List X) (z : Option X) :
    (frontCells r a k l z).Emits (fold (r.groupOf a) z (l.take k))
      (2+(l.take k).length*itemCharge) := by
  induction k generalizing l z with
  | zero => exact ⟨rfl,rfl⟩
  | succ k h =>
    cases l with
    | nil => exact ⟨rfl,rfl⟩
    | cons i is =>
      obtain ⟨w,e⟩ := h is (consider (r.groupOf a) i z)
      obtain ⟨p,q⟩ := vote_ok r a i z
      simp only [frontCells,Evaluation.Emits,w,List.length_append,List.length_cons,List.length_nil,
        List.take_succ_cons,fold_cons,e,q,p]
      refine ⟨trivial,?_⟩
      have c : itemCharge = pollCharge + 11 := rfl
      rw [Nat.succ_mul]
      omega

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

