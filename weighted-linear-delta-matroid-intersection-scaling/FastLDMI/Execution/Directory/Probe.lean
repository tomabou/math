import FastLDMI.Execution.Directory.Fold

/-! # Selecting at one address using the membership bit and two directory reads -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

/-- Read the base pointer and the written bit. The third access reads
either the new value or the image of the base pointer. -/
def lookup (r : Directory X) (a : X) : Evaluation X :=
  let origin := r.base a
  let bit := decide (a ∈ r.written)
  ⟨if bit then r.values a else r.remap origin,
    [.load,.load,.store,.store,.jump,.load,.load,.branch,.load,.load,.store,.jump]⟩

def keyCharge := callWith 2 + 3*fetch1 + test1 + produce 1

theorem lookup_ok (r : Directory X) (a : X) :
    (lookup r a).Emits (r.key a) keyCharge :=
  ⟨by simp [lookup,Directory.key],rfl⟩

def vote (r : Directory X) (a x : X) (best : Option X) : Evaluation (Option X) :=
  let present := decide (x ∈ r.listed)
  let k := lookup r x
  let j := lookup r a
  let allow := present && decide (k.value = j.value)
  let better := match best with
    | none => some x
    | some i => if i < x then some x else best
  ⟨if allow then better else best,
    [.load] ++ k.events ++ j.events ++ [.compare,.arithmetic,.tag,.load,.compare,.branch,.branch,.load,.store,.jump]⟩

def pollCharge := fetch1 + 2*keyCharge + test1 + test1 + test1 + produce 1 + 4

theorem vote_ok (r : Directory X) (a x : X) (best : Option X) :
    (vote r a x best).Emits (consider (r.groupOf a) x best) pollCharge :=
  ⟨by cases best <;> simp [vote,(lookup_ok r x).1,(lookup_ok r a).1,Directory.groupOf,consider],rfl⟩

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

