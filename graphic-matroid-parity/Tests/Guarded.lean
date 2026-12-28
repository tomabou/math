import GMP.Execution.Table

/-!
# Avoiding any large reverse offset on unused storage

The usual scalar convention bounds unused words by the same polynomial
as used words. Correctness holds even without that convention. This
optional implementation also guards the reverse multiplication, so
its operand is bounded by the current population whatever the contents.
The two extra events belong to the guarded variant only.
-/

namespace GMP.Execution.Guarded

open GMP.Structures.Raw

def select (j : ℕ) (inside : Bool) : Log ℕ :=
  choose (pureVal inside) (fun _ => pureVal j) (fun _ => pureVal 0)

/-- Insert a guard and one binding into the membership test. -/
def check (s : State) (i : ℕ) : Log (ℕ × Bool) :=
  join (op .arithmetic (3*i)) fun a =>
  join (op .load (cell s.2 a)) fun j =>
  join (op .compare (decide (j < s.1))) fun within =>
  join (select j within) fun bounded =>
  join (op .arithmetic (3*bounded)) fun z =>
  join (op .arithmetic (z+2)) fun x =>
  join (op .load (cell s.2 x)) fun k =>
  join (op .compare (decide (k = i))) fun back =>
  join (op .logic (within && back)) fun found =>
  pureVal (j,found)

theorem offset (s : State) (i : ℕ) :
    let j := pos s i
    let k := (select j (decide (j < s.1))).1
    3*k+2 < 3 * max 1 s.1 := by
  simp only [select,choose,pureVal,decide_eq_true_eq]
  split <;> simp only <;> omega

/-- Exact event insertion after the first three bound operations. -/
theorem splice (s : State) (i : ℕ) :
    let a := Table.check s i
    check s i = (a.1,a.2.take 6 ++ [.guard,.assign] ++ a.2.drop 6) := by
  by_cases h : cell s.2 (3*i) < s.1
  · simp only [check,Table.check,select,join,choose,op,pureVal,h,decide_true,ite_true]
    rfl
  · simp only [check,Table.check,select,join,choose,op,pureVal,h,decide_false,
      Bool.false_eq_true,ite_false]
    rfl

/-- Both `Table.get` and `Table.put` start with `join (Table.check s i)`.
The tail can depend on the complete membership-test result. -/
theorem continuation {X : Type} (s : State) (i : ℕ) (k : ℕ × Bool → Log X) :
    let a := join (Table.check s i) k
    let b := join (check s i) k
    b.1 = a.1 ∧ b.2.length = a.2.length + 2 := by
  simp only [splice,join,List.length_append,List.length_take,List.length_drop,
    List.length_cons,List.length_nil,true_and]
  omega

end GMP.Execution.Guarded
