import GMP.Trail.Lift

/-!
# Locating a prefix boundary

Two tests will be used. One compares remaining lengths. The
other tests the position level and membership in a cut interval.
At each stride we test the last position that would be skipped.
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

variable {p : Bank} {d : Atlas} {z : Index}

abbrev Window := Bool × ℕ × ℕ × ℕ

def tally (t : Index) (i : ℕ) := (jumpAt t.2 t.1 i).2.2

def accepts (t : Index) (q : Window) (i : ℕ) :=
  if i = 0 then false else
  if q.1 then decide (q.2.1 < tally t i)
  else
    let e := slot t.2.1 i
    decide (e.2.2.1 < q.2.1) && decide (q.2.2.1 ≤ e.2.2.2) && decide (e.2.2.2 < q.2.2.2)

@[simp] theorem rejects (t : Index) (q : Window) : accepts t q 0 = false := by
  simp [accepts]

abbrev Job := (Index × Window) × ℕ

def advance (x : ℕ × Job) : ℕ :=
  let t := x.2.1.1
  let q := x.2.1.2
  let p := jumpAt t.2 (t.1-x.1) x.2.2
  if accepts t q p.2.1 then p.1 else x.2.2

def advance_code : Formula Bit advance := by fixed_formula

def tick (x : ℕ × Job) : Run Job :=
  Cost.bind (advance_code.run x) fun i => ret (x.2.1,i)

theorem tick_checked : Checked Bit tick := by certify_cost [advance_code.check]

theorem tick_eq (j : ℕ) (x : Job) :
    tick (j,x) = ((x.1,advance (j,x)),(advance_code.run (j,x)).2+1) := by
  simp only [tick,Cost.bind,ret,advance_code.value,add_zero]

def sweep (x : ℕ × Job) : Run (ℕ × Job) :=
  Cost.loop x.1 (fun j s => Cost.frame tick (s.1,j,s.2)) x

theorem sweep_checked : Checked Bit sweep := by
  refine Checked.loop (body := fun u : ℕ × ℕ × Job => Cost.frame tick (u.2.1,u.1,u.2.2))
    (.fst .arg) ?_
  certify_cost [tick_checked]

def search (x : Job) : Run Job :=
  Cost.bind (Cost.add x.1.1.1 1) fun n => Cost.bind (sweep (n,x)) fun y => ret y.2

theorem search_checked : Checked Bit search := by certify_cost [sweep_checked]

def proceed (x : Job) (n : ℕ) :=
  Cost.loop n (fun j (s : ℕ × Job) => Cost.frame tick (s.1,j,s.2)) (x.1.1.1+1,x)

end GMP.Trail
