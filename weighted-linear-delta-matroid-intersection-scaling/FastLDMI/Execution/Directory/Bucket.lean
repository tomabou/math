import FastLDMI.Execution.Directory.Prefix

/-! # A running maximum across a sequence of bucket handles -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

def bucketCharge := test1+fetch1+2*pass1+2*arith1+callWith 2

def buckets (r : Directory X) (a : X) (k : ℕ) :
    List X → Option X → Evaluation (Option X)
  | [],z => ⟨z,[.tag]⟩
  | j::l,z =>
    let hit := frontCells r a k (r.index j) z
    let tail := buckets r a k l hit.value
    ⟨tail.value,[.tag,.load,.load,.load,.index,.store,.jump] ++ hit.events ++
      [.store,.jump] ++ tail.events⟩

theorem buckets_ok (r : Directory X) (a : X) (k : ℕ) (l : List X) (z : Option X) :
    (buckets r a k l z).Emits (fold (r.groupOf a) z (lists r.index k l))
      (1+l.length*bucketCharge+(lists r.index k l).length*itemCharge) := by
  induction l generalizing z with
  | nil => exact ⟨rfl,rfl⟩
  | cons j l h =>
    have e : lists r.index k (j::l) = (r.index j).take k ++ lists r.index k l := by
      simp only [lists,List.flatMap_cons]
    obtain ⟨w,v⟩ := h (fold (r.groupOf a) z ((r.index j).take k))
    obtain ⟨u,p⟩ := prefix_ok r a k (r.index j) z
    simp only [buckets,Evaluation.Emits,w,List.length_append,List.length_cons,List.length_nil,
      e,fold_join,v,u,p]
    refine ⟨trivial,?_⟩
    have t : bucketCharge = 11 := rfl
    rw [Nat.succ_mul,Nat.add_mul]
    omega

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

