import FastLDMI.Execution.Directory.Probe

/-! # One forward pass provides both the best point and the bucket limit -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def itemCharge :=
  readNode 2+test1+produce 2+2*pass1+test1+readNode 2+fetch1+2*keyCharge+
    test1+test1+test1+produce 1

/-- The cursor advances even when the new point loses the comparison. -/
def points (r : Directory X) (a : X) :
    List X → ℕ → Option X → Evaluation (ℕ × Option X)
  | [],u,z => ⟨(u,z),[.tag]⟩
  | i::is,u,z =>
    let v := vote r a i z
    let tail := points r a is (u+1) v.value
    ⟨tail.value,[.tag,.load,.load,.index,.store,.load] ++ v.events ++
      [.load,.store,.store,.jump,.jump] ++ tail.events⟩

theorem points_ok (r : Directory X) (a : X) (l : List X) (u : ℕ) (z : Option X) :
    (points r a l u z).Emits (u+l.length,fold (r.groupOf a) z l)
      (1+l.length*itemCharge) := by
  induction l generalizing u z with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is h =>
    let v := vote r a i z
    obtain ⟨w,e⟩ := h (u+1) v.value
    obtain ⟨p,q⟩ := vote_ok r a i z
    unfold v at w e
    rw [p] at w e
    simp only [points,Evaluation.Emits,w,List.length_append,List.length_cons,List.length_nil,
      fold_cons,e,q,p]
    exact ⟨by congr 1; omega,by
      have c : itemCharge = pollCharge + 11 := rfl
      rw [Nat.succ_mul]
      omega⟩

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

