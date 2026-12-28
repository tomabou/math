import GMP.Time.Search.CanopyRows

/-!
# Installing a split and its binary lifts
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

namespace Tree

def append (p : Tree) (c : Keys) : ℕ → Tree
| 0 => p
| j+1 => (p.append c j).push (nextRow c j)

def keys (p : Tree) (i : ℕ) (v : Plan) : Keys := (p.depth i+1,i,v)

def split (p : Tree) (i : ℕ) (v : Plan) :=
  (p.close i).append (p.keys i v) 5

theorem append_count (p : Tree) (c : Keys) (n : ℕ) :
    (p.append c n).count = p.count+n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [append,push]; exact congrArg (·+1) ih

theorem split_count (p : Tree) (i : ℕ) (v : Plan) : (p.split i v).count = p.count+5 := by
  rw [split,append_count,close_count]

end Tree

abbrev Step := Keys × Store

def put (z : ℕ × Step) : Run Step :=
  Cost.bind (make (z.2.1,z.1)) fun r =>
  Cost.frame push (z.2.1,z.2.2,r)

def fork (z : Store × ℕ × Plan) : Run Store :=
  Cost.bind (row (z.1,z.2.1)) fun r =>
  Cost.bind (Cost.add r.2.1.1 1) fun d =>
  Cost.bind (Cost.frame close ((d,z.2),z.1,z.2.1)) fun w =>
  Cost.bind (Cost.loop 5 (fun i s => put (i,s)) w) fun y => ret y.2

theorem put_checked : Checked Bit put := by certify_cost [make_expr,push_checked]
theorem fork_checked : Checked Bit fork := by certify_cost [row_expr,close_checked,put_checked]

variable {p : Tree} {h i : ℕ} {s : Store} {c : Keys}

theorem Records.put (g : Records p h s) (a : c.2.1 < p.count) (n : ℕ) :
    ∃ y d, Cost.loop n (fun j z => Canopy.put (j,z)) (c,s) = ((c,y),d) ∧
      Records (p.append c n) h y ∧ d ≤ 1+n*(24+13*h) := by
  induction n with
  | zero => exact ⟨s,1,rfl,g,by simp⟩
  | succ n ih =>
    obtain ⟨y,d,r,u,w⟩ := ih
    have lt : (nextRow c n).2.1.2 < (p.append c n).count :=
      (Tree.append_count p c n).symm ▸ (show c.2.1 < p.count+n by omega)
    obtain ⟨t,b,l⟩ := u.push lt
    obtain ⟨m,q,e⟩ := make_spec c n
    refine ⟨t,d+(m+(8+13*h)+1)+2,?_,l,?_⟩
    · rw [Cost.loop_succ,r]
      simp only [ Canopy.put,Cost.bind,q,Cost.frame,b]
    rw [Nat.succ_mul n (24+13*h)]
    omega

theorem Records.fork (g : Records p h s) (a : i < p.count) (v : Plan) :
    ∃ y d, Canopy.fork (s,i,v) = (y,d) ∧ Records (p.split i v) h y ∧ d ≤ 133+65*h := by
  obtain ⟨z,q,t⟩ := g.close a
  obtain ⟨y,d,e,u,b⟩ := t.put (c:=p.keys i v) a 5
  refine ⟨y,1+(1+(6+(d+0+1)+1)+1)+1,?_,u,by omega⟩
  unfold Tree.keys Tree.depth at e
  simp only [Canopy.fork,Cost.bind,g.row a,Cost.add,Cost.frame,q,e,ret]

end GMP.Search.Canopy

