import FastLDMI.Blocking.Pipe.Scalar.ForecastRun
import FastLDMI.Execution.Steps.Events

/-! A single minimum, a shared source read and two ordered writes to the need array. -/

namespace FastLDMI.BranchCosts
open LDMI Steps Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Activation

open Control
noncomputable section
variable {n : ℕ}

/-- The link cell has already been fetched and tested. On the absent path we
supply zero and jump past the release block. Only a present link needs a payload. -/
def debit (f : CursorMap n) (r : Refund n) (i : Fin n) :
    Option (Fin n) → Evaluation (CursorMap n × ℕ)
  | none => ⟨(r.need,0),[.literal,.jump]⟩
  | some j =>
    let a := r.need j
    let b := f i
    let x := if a ≤ b then a else b
    ⟨(Function.update r.need j (a-x),x),[.load,.fetch,.fetch,.compare,.branch,.arithmetic,.store]⟩

theorem debit_exact (l : Links n) (f : CursorMap n) (r : Refund n) (i : Fin n) :
    (debit f r i (l i)).Emits (release l f r i,nextTake l f r i)
      (if (l i).isSome then 7 else 2) := by
  cases e : l i <;> simp [debit,Evaluation.Emits,release,nextTake,e,min_def]

/-- One comparison, one ordinary nonnegative subtraction, one zero. -/
def difference (b z : ℕ) : Evaluation (ℕ × ℕ) :=
  if z ≤ b then ⟨(b-z,0),[.compare,.branch,.arithmetic,.literal]⟩
  else ⟨(0,z-b),[.compare,.branch,.literal,.arithmetic]⟩

theorem difference_exact (b z : ℕ) : (difference b z).Emits (b-z,z-b) 4 := by
  unfold difference
  split <;> simp [Evaluation.Emits] <;> omega

/-- In-place pass over the three distinct `refund` arrays. The output is
the same triple of handles, returned by one load, one store and one jump.
The two writes to `need` retain their order even when the indices coincide. -/
def move (l : Links n) (h p f : CursorMap n) (r : Refund n) (i : Fin n) :
    Evaluation (Refund n) :=
  let u := debit f r i (l i)
  let b := p i + u.value.2
  let v := difference b (h i)
  ⟨⟨Function.update u.value.1 i v.value.1,Function.update r.moved i u.value.2,
      Function.update r.left i v.value.2⟩,
    [.load,.load,.load,.fetch,.tag,.branch] ++ u.events ++ [.fetch,.fetch,.arithmetic] ++
      v.events ++ [.store,.store,.store,.load,.store,.jump]⟩

theorem move_exact (l : Links n) (h p f : CursorMap n) (r : Refund n) (i : Fin n) :
    (move l h p f r i).Emits (transfer l h p f r i).value (transfer l h p f r i).cost := by
  obtain ⟨a,b⟩ := debit_exact l f r i
  obtain ⟨c,d⟩ := difference_exact (p i + nextTake l f r i) (h i)
  simp only [move,Evaluation.Emits,transfer,a,c,List.length_append,b,d,List.length_cons,
    List.length_nil,true_and]
  split <;> rfl

end
end FastLDMI.BranchCosts
