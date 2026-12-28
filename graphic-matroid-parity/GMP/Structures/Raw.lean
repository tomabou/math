import GMP.Structures.Auto
import Mathlib.Data.Finset.Card

/-!
# Lazily initialized index arrays on arbitrary storage

The backing array may have any contents. Three scalar slots per
logical address support a dense list of touched indices and their
inverse. Initialization only resets a counter. Each call reads and
checks both directions before using a value. The operations below
have the same cost on all initial contents.
-/

namespace GMP.Structures.Raw

open GMP.Cost

/-- The second parameter is storage, with no initialization hypothesis. -/
def start (a : Array ℕ) : Run State := ret (0,a)

def clear (s : State) : Run State := ret (0,s.2)

/-- Validate an old position by a complete round trip. -/
def probe (s : State) (i : ℕ) : Run (ℕ × Bool) :=
  Cost.bind (Cost.mul 3 i) fun x =>
  Cost.bind (Cost.read s.2 x 0) fun j =>
  Cost.bind (Cost.lt j s.1) fun below =>
  Cost.bind (Cost.mul 3 j) fun z =>
  Cost.bind (Cost.add z 2) fun a =>
  Cost.bind (Cost.read s.2 a 0) fun k =>
  Cost.bind (Cost.eq k i) fun back =>
  Cost.bind (Cost.conj below back) fun ok =>
  ret (j,ok)

/-- The answer is zero until the first write since the last reset. -/
def peek (s : State) (i : ℕ) : Run ℕ :=
  Cost.bind (probe s i) fun p =>
  Cost.bind (Cost.mul 3 i) fun x =>
  Cost.bind (Cost.add x 1) fun a =>
  Cost.bind (Cost.read s.2 a 0) fun y =>
  branch (ret p.2) (fun _ => ret y) (fun _ => ret 0)

/-- Append a new location or reuse its old position, editing three cells. -/
def put (s : State) (i v : ℕ) : Run State :=
  Cost.bind (probe s i) fun p =>
  Cost.bind (branch (ret p.2) (fun _ => ret (p.1,0)) (fun _ => ret (s.1,1))) fun sel =>
  Cost.bind (Cost.add s.1 sel.2) fun c =>
  Cost.bind (Cost.mul 3 sel.1) fun z =>
  Cost.bind (Cost.add z 2) fun a =>
  Cost.bind (Cost.mul 3 i) fun x =>
  Cost.bind (Cost.add x 1) fun y =>
  Cost.bind (Cost.edit ((c,y,v,a,i),s.2) x sel.1) fun b =>
  Cost.bind (Cost.edit b b.1.2.1 b.1.2.2.1) fun d =>
  Cost.edit (d.1.1,d.2) d.1.2.2.2.1 d.1.2.2.2.2

section

variable {F : Type} [Field F] [DecidableEq F]

theorem start_checked : Checked F start := by certify_cost
theorem clear_checked : Checked F clear := by certify_cost
theorem probe_checked : Expr F (fun u : State × ℕ => probe u.1 u.2) := by certify_cost
theorem peek_checked : Expr F (fun u : State × ℕ => peek u.1 u.2) := by certify_cost
theorem put_checked : Checked F (fun u : State × ℕ × ℕ => put u.1 u.2.1 u.2.2) := by
  certify_cost

end

def slot (s : State) (i : ℕ) := if Seen s i then pos s i else s.1
def next (s : State) (i : ℕ) := s.1 + if Seen s i then 0 else 1

def store (s : State) (i v : ℕ) : State :=
  (next s i, ((s.2.setIfInBounds (3*i) (slot s i)).setIfInBounds (3*i+1) v).setIfInBounds
    (3*slot s i+2) i)

theorem probe_eq (s : State) (i : ℕ) :
    probe s i = ((pos s i, decide (Seen s i)),16) := by
  have dc (a b : Prop) [Decidable a] [Decidable b] :
      (decide a && decide b) = decide (a ∧ b) := by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb]
  exact congrArg (fun b => ((pos s i,b),(16 : ℕ)))
    (dc (pos s i < s.1) (key s (pos s i) = i))

theorem peek_eq (s : State) (i : ℕ) : peek s i = (value s i,24) := by
  simp only [peek,probe_eq,Cost.bind,Cost.mul,Cost.read,Cost.add,ret,branch,value]
  by_cases h : Seen s i <;> simp [h,data,cell]

theorem put_eq (s : State) (i v : ℕ) : put s i v = (store s i v,34) := by
  simp only [put,probe_eq,Cost.bind,Cost.mul,Cost.write,Cost.edit,Cost.add,ret,branch,store,next,slot]
  by_cases h : Seen s i <;> simp [h]

end GMP.Structures.Raw
