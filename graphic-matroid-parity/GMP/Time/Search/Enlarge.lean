import GMP.Time.Search.Arena

/-!
# Checked append to one vector

The unchanged prefix in the large array is shared by the other
vectors. The copy cost is charged to the increase in capacity.
-/

namespace GMP.Search.Arena

open GMP.Cost GMP.Graphic

abbrev Row := Arena.Cell × Array ℕ
abbrev Request := (ℕ × ℕ × Array Arena.Cell) × Row

def prepare (w : Row) : Run Row :=
  let h := w.1
  branch (Cost.lt h.2.1 h.2.2) (fun _ => ret w)
    (fun _ => Cost.bind (Cost.size w.2) fun z =>
      Cost.bind (Cost.add h.2.2 h.2.2) fun j =>
      Cost.bind (Cost.add j 1) fun k =>
      Cost.bind (Cost.frame relocate ((z,h.2.1),(h.1,k),w.2)) fun t =>
      ret ((t.1.1,t.1.2,t.2.1.2),t.2.2))

theorem prepare_checked : Checked Bit prepare := by certify_cost [relocate_checked]

def extendRow (h : Arena.Cell) (a : Array ℕ) : Row :=
  if h.2.1 < h.2.2 then (h,a)
  else ((a.size,h.2.1,2*h.2.2+1),grown a h.1 (2*h.2.2+1))

theorem prepare_spec (h : Arena.Cell) (a : Array ℕ) :
    prepare (h,a) = (extendRow h a,if h.2.1 < h.2.2 then 2 else 20 + 20*h.2.2) := by
  rcases h with ⟨b,l,c⟩
  by_cases lt : l < c <;>
    simp [prepare,branch,Cost.lt,lt,ret,Cost.bind,Cost.add,Cost.size,
      Cost.frame,relocate_eq,extendRow,two_mul]
  omega

def finish (w : Request) : Run Store :=
  let h := w.2.1
  Cost.bind (Cost.add h.1 h.2.1) fun j =>
  Cost.bind (Cost.add h.2.1 1) fun k =>
  Cost.bind (Cost.edit (((w.1.1,(h.1,k,h.2.2)),w.1.2.2),w.2.2) j w.1.2.1) fun t =>
  Cost.bind (Cost.edit (t.2,t.1.2) t.1.1.1 t.1.1.2) fun r =>
  ret (r.2,r.1)

theorem finish_checked : Checked Bit finish := by certify_cost

def insert (s : Store) (i x : ℕ) (z : Row) : Store :=
  let h := z.1
  (s.1.setIfInBounds i (h.1,h.2.1+1,h.2.2),
    z.2.setIfInBounds (h.1+h.2.1) x)

def add (w : Store × ℕ × ℕ) : Run Store :=
  Cost.bind (Cost.read w.1.1 w.2.1 (0,0,0)) fun h =>
  Cost.bind (Cost.frame prepare ((w.2.1,w.2.2,w.1.1),h,w.1.2)) finish

theorem add_checked : Checked Bit add := by certify_cost [prepare_checked,finish_checked]

def row (s : Store) (i : ℕ) := extendRow (header s i) s.2

def put (s : Store) (i x : ℕ) := insert s i x (row s i)

theorem add_spec (s : Store) (i x : ℕ) :
    Arena.add (s,i,x) = (put s i x,if count s i < cap s i then 13 else 31+20*cap s i) := by
  have f (z : Row) : finish ((i,x,s.1),z) = (insert s i x z,8) := rfl
  simp only [add,Cost.bind,Cost.read,Cost.frame,prepare_spec,f,put,row,count,cap,header]
  by_cases h : (s.1[i]?.getD (0,0,0)).2.1 < (s.1[i]?.getD (0,0,0)).2.2 <;> simp [h]
  omega

end GMP.Search.Arena
