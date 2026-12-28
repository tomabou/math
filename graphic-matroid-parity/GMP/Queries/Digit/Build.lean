import GMP.Queries.Digit.Terminals

/-!
# Initialization and recursive digit program

The depth is a parameter of the code. It is independent of the
number of elements, the number of graph vertices and the radix.
Only the dimensions M,N and the radix F are inputs. Higher place
values are computed by multiplication.
-/

namespace GMP.Queries.Digit.Dynamic

open GMP.Cost GMP.Structures GMP.Structures.Mutations

abbrev Settings := Conf × ℕ

variable {A R S K : Type} {F M j N d : ℕ}
  {f : A → List R} {s : Multiset (Row A)}

def block (b : A) (n : ℕ) : Run (Array (Row A)) := alloc n (0,0,0,b)

def create (b : A) (w : Settings) : Run (Local A) :=
  Cost.bind (Cost.mul w.2 w.1.2.1) fun t =>
  Cost.bind (Cost.add w.1.1 t) fun n =>
  Cost.bind (Rings.start n) fun r =>
  Cost.bind (block b w.1.1) fun v =>
  ret ((w.1,v),r)

def build (b : A) (sub : Settings → Run S) (w : Settings) :
    Run (Stage A (Registry A) S) :=
  Cost.bind (create b w) fun u =>
  Cost.bind (initial b w.1.1) fun m =>
  Cost.bind (Cost.mul w.1.2.2 w.1.2.1) fun t =>
  let z := frame sub ((u,m),(w.1.1,w.1.2.1,t),w.2)
  ((z.1.1.1,z.1.1.2,z.1.2),z.2)

def store : ℕ → Type → Type
  | 0, X => Registry X
  | e+1, X => Stage X (Registry X) (store e (X × X))

def setup : (e : ℕ) → {X : Type} → X → Settings → Run (store e X)
  | 0, _, b, w => initial b w.1.1
  | e+1, _, b, w => build b (setup e (b,b)) w

def step : (e : ℕ) → {X : Type} → Action X (store e X)
  | 0, _ => record
  | e+1, _ => cascade record (step e)

def Stored (M F N : ℕ) : (e j : ℕ) → {X : Type} → Relation X (store e X)
  | 0, _, _ => Index M
  | e+1, j, _ => Holds M F j N (Index M) (Stored M F N e (j+1))

def charge : ℕ → ℕ
  | 0 => 1
  | e+1 => 51+3*1+3*charge e

section
variable [Field K] [DecidableEq K]

theorem create_checked (k : Scalar K A) (b : A) :
    Checked K (create b) := by certify_cost [Rings.start_checked (F := K)]

theorem build_checked (k : Scalar K A) (b : A)
    {sub : Settings → Run S} (h : Checked K sub) :
    Checked K (build b sub) := by
  certify_cost [create_checked k b,initial_checked k b]

theorem setup_checked (k : Scalar K A) (b : A) (d : ℕ) : Checked K (setup d b) := by
  induction d generalizing A with
  | zero =>
    exact Checked.input (p := fun w : Settings => w.1.1)
      (.take .index (.fst (.fst .arg))) (initial_checked k b)
  | succ d ih => exact build_checked k b (ih (.pair k k) (b,b))

theorem step_checked (k : Scalar K A) (d : ℕ) : Checked K (step d (X := A)) := by
  induction d generalizing A with
  | zero => exact record_checked k
  | succ d ih => exact cascade_checked k (record_checked k) (ih (.pair k k))

end

theorem step_spec (pos : 0 < F) (f : A → List R) :
    Supports (step d) (Legal M F j N f) (Stored M F N d j) (charge d) := by
  induction d generalizing A j with
  | zero => exact record_spec
  | succ d ih => exact cascade_spec pos record_spec (ih (j := j+1) (both f))

end GMP.Queries.Digit.Dynamic
