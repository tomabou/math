import FastLDMI.CounterAudit.Cut
import FastLDMI.Audit.Sites.Fresh
import FastLDMI.Execution.Steps.Events

/-! Read at most three list tags to select a survey leaf. Each short path writes its sparse normal. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

open Audit.Sites Steps

section
variable (K : Type) [Field K] [DecidableEq V]

private def doneLeaf (l : List V) (v : V) (f : V → Option K) : Option (Label V K) :=
  some ⟨l,v,fun i => (f i).getD (Star.unitVec K v i)⟩

private def mark (v i : V) (f : V → Option K) :=
  Function.update f i (some (if i = v then 1 else 0))

/-- Inspect the first tag. At each nonempty cell that could be short,
retain its head and inspect the next tag. The two-element case stores
the second coefficient first, as in the original paint loop. -/
def short (v : V) (l : List V) : Measured (Option (Label V K)) :=
  let first : List Event := [.tag,.branch]
  let more : List Event := [.load,.load,.tag,.branch]
  let cell : List Event := [.compare,.branch,.literal,.store]
  let done : List Event := [.allocate,.load,.store,.load,.store,.load,.store,.load,.store,.jump]
  let empty : V → Option K := fun _ => none
  match l with
  | [] => ⟨doneLeaf K l v empty, (first ++ done).length⟩
  | [x] => ⟨doneLeaf K l x (mark K x x empty), (first ++ more ++ cell ++ done).length⟩
  | [x,y] =>
      ⟨doneLeaf K l x (mark K x x (mark K x y empty)),
        (first ++ more ++ more ++ cell ++ cell ++ done).length⟩
  | _::_::_::_ => ⟨none,(first ++ more ++ more).length⟩

theorem short_small (v : V) (l : List V) (h : l.length ≤ 2) :
    short K v l = observe some (writeLeaf K v l) := by
  match l with
  | [] | [_] | [_,_] => rfl
  | _::_::_::_ => simp only [List.length_cons] at h; omega

theorem short_large (v : V) (l : List V) (h : 2 < l.length) :
    short K v l = ⟨none,10⟩ := by
  match l with
  | [] | [_] | [_,_] => simp at h
  | _::_::_::_ => rfl
end

theorem split_time : 10+28 = recurseFee := rfl

end Sizes
end
end FastLDMI.CounterAudit
