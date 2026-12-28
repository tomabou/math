import GMP.Execution.Log

/-!
# Expanding the operations of an initially empty sparse array

The code for the concrete table reads both the stale position and
its reverse image. Its sequence of primitive events does not depend on
whether the position was stale. In particular the sparse object can use
the same log for every realization of the unused storage.
-/

namespace GMP.Execution

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

namespace Table

open GMP.Structures.Raw

def check (s : State) (i : ℕ) : Log (ℕ × Bool) :=
  join (op .arithmetic (3*i)) fun a =>
  join (op .load (cell s.2 a)) fun j =>
  join (op .compare (decide (j < s.1))) fun within =>
  join (op .arithmetic (3*j)) fun z =>
  join (op .arithmetic (z+2)) fun x =>
  join (op .load (cell s.2 x)) fun k =>
  join (op .compare (decide (k = i))) fun back =>
  join (op .logic (within && back)) fun found =>
  pureVal (j,found)

def get (s : State) (i : ℕ) : Log ℕ :=
  join (check s i) fun p =>
  join (op .arithmetic (3*i)) fun x =>
  join (op .arithmetic (x+1)) fun a =>
  join (op .load (cell s.2 a)) fun y =>
  choose (pureVal p.2) (fun _ => pureVal y) (fun _ => pureVal 0)

def put (s : State) (i v : ℕ) : Log State :=
  join (check s i) fun p =>
  join (choose (pureVal p.2) (fun _ => pureVal (p.1,0)) (fun _ => pureVal (s.1,1))) fun sel =>
  join (op .arithmetic (s.1+sel.2)) fun c =>
  join (op .arithmetic (3*sel.1)) fun z =>
  join (op .arithmetic (z+2)) fun a =>
  join (op .arithmetic (3*i)) fun x =>
  join (op .arithmetic (x+1)) fun y =>
  join (op .store (s.2.setIfInBounds x sel.1)) fun b =>
  join (op .store (b.setIfInBounds y v)) fun d =>
  op .store (c,d.setIfInBounds a i)

def edit (z : Backing × ℕ × ℕ) : Log Backing :=
  choose (op .compare (decide (z.2.1 < z.1.1)))
    (fun _ => carry (fun s => put s z.2.1 z.2.2) z.1)
    (fun _ => pureVal z.1)

theorem checked (s : State) (i : ℕ) : erase (check s i) = probe s i := rfl

theorem get_eq (s : State) (i : ℕ) : erase (get s i) = peek s i := by
  simp only [get,erase_join,erase_choose,checked]
  rfl

theorem put_eq (s : State) (i v : ℕ) : erase (put s i v) = GMP.Structures.Raw.put s i v := by
  simp only [put,erase_join,erase_choose,checked]
  rfl

theorem edit_eq (z : Backing × ℕ × ℕ) : erase (edit z) = Sparse.update z := by
  simp only [edit,erase_choose,erase_carry,put_eq]
  rfl

/-- Use a concrete call on zero stored cells to specify the common list
of events. This is a fixed list, independent of the address range. -/
def getLog := (get (0,#[]) 0).2
def putLog := (put (0,#[]) 0 0).2

theorem get_log (s : State) (i : ℕ) : (get s i).2 = getLog := by
  unfold get
  simp only [join,choose,pureVal,op]
  cases (check s i).1.2 <;> rfl

theorem put_log (s : State) (i v : ℕ) : (put s i v).2 = putLog := by
  unfold put
  simp only [join,choose,pureVal,op]
  cases (check s i).1.2 <;> rfl

end Table

end GMP.Execution
