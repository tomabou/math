import FastLDMI.Blocking.Pipe.Tier.LiteCredit
import FastLDMI.Execution.Steps.Events

/-! # A forward selection over the visits of a changing directory -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

variable (Z : Finset X)

/-- Updates at different positions commute, including repeated keys. -/
theorem commute (u v : X) (best : Option X) :
    consider Z u (consider Z v best) = consider Z v (consider Z u best) := by
  by_cases s : u ∈ Z
  · by_cases t : v ∈ Z
    · cases best <;> simp only [consider,s,t,if_true] <;> split_ifs <;> grind
    · simp [consider,t]
  · simp [consider,s]

def fold (best : Option X) (xs : List X) :=
  xs.foldl (fun a i => consider Z i a) best

theorem fold_cons (x : X) (xs : List X) (z : Option X) :
    fold Z z (x::xs) = fold Z (consider Z x z) xs := rfl

theorem fold_push (x : X) (xs : List X) (z : Option X) :
    fold Z (consider Z x z) xs = consider Z x (fold Z z xs) := by
  induction xs generalizing z with
  | nil => rfl
  | cons a l h => rw [fold_cons,commute Z a x,h,fold_cons]

theorem fold_join (z : Option X) (l r : List X) :
    fold Z z (l ++ r) = fold Z (fold Z z l) r := List.foldl_append

theorem fold_eq (l : List X) : fold Z none l = selectTop Z l := by
  induction l with
  | nil => rfl
  | cons x l h => rw [fold_cons,fold_push,h,selectTop]

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

