import GMP.Time.Search.Links

/-!
# Creating and editing the cut ledger

All arrays have fixed linear capacity except for their logical
lengths. The parent links use raw and creation slots in one table.
Ordinary Grow updates only the port.
-/

namespace GMP.Search.Cuts.Book

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input GMP.Search.Union Change

def empty (N : ℕ) : Run Book :=
  Cost.bind (Cost.mul 2 N) fun D =>
  Cost.bind (Cost.extend (N,D) N 0) fun a =>
  Cost.bind (Cost.extend a a.1.2 0) fun b =>
  Cost.bind (Cost.extend b b.1.1.2 ((0,0,0) : Header)) fun z =>
  ret ((z.1.1.1.1,0),z.1.1.2,z.1.2,z.2)

theorem empty_checked : Checked Bit empty := by certify_cost

theorem empty_eq (N : ℕ) :
    empty N = (((N,0),Array.replicate N 0,Array.replicate (2*N) 0,
      Array.replicate (2*N) (0,0,0)),8+15*N) := by
  simp only [empty,Cost.mul,Cost.bind,Cost.extend,Cost.alloc,ret,Prod.mk.injEq,true_and]
  omega

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Change.Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {f : Family (Node n m)} {q : Book}

theorem initial (c : Config (Node n m)) (M : Node n m → Node n m → Bit) (v : Node n m) :
    (empty (Tree.capacity n m)).1.Holds (c.start M) (Family.empty v) := by
  rw [empty_eq]
  refine ⟨?_,Family.empty_sound _ _ _,Nat.zero_le _⟩
  refine ⟨rfl,rfl,Array.size_replicate,Array.size_replicate,Array.size_replicate,?_,
    fun _ h => (Nat.not_lt_zero _ h).elim,?_,?_⟩
  · intro z
    simp [port,ports,elt,bound z,Family.empty,address]
  · intro r on
    cases r with
    | raw z =>
      have h : num z < 2*Tree.capacity n m := by have := bound z; omega
      simp [link,links,elt,slot_raw,h,Family.empty,wallId]
    | wall i => exact (Nat.not_lt_zero _ on).elim
  · intro i _ hi
    have h : Tree.capacity n m+i < 2*Tree.capacity n m := by omega
    simp [link,links,elt,h]

def setPort (z : (ℕ × ℕ) × Book) : Run Book :=
  Cost.bind (Cost.edit ((z.2.1,z.2.2.2),z.2.ports) z.1.1 z.1.2) fun u =>
  ret (u.1.1,u.2,u.1.2)

theorem setPort_checked : Checked Bit setPort := by certify_cost

def assign (q : Book) (i j : ℕ) : Book :=
  (q.1,q.ports.setIfInBounds i j,q.2.2)

theorem setPort_eq (q : Book) (i j : ℕ) :
    setPort ((i,j),q) = (q.assign i j,2) := rfl

theorem assign_read (h : q.Stores f) (x b : Node n m) (j : ℕ) :
    (q.assign (num b) j).port (num x) = if x = b then j else address (f.port x) := by
  change elt (q.ports.setIfInBounds (num b) j) (num x) = _
  rw [get_write _ _ _ _ (h.psize.symm ▸ bound x)]
  by_cases e : x = b
  · simp [e]
  rw [ite_eq_right e,ite_eq_right (Names.injective.ne e),← h.top]
  rfl

theorem assign_store (h : q.Stores f) (b z : Node n m) :
    (q.assign (num b) (num z)).Stores (f.paired b z) := by
  refine ⟨h.dimension,h.length,(Array.size_setIfInBounds ..).trans h.psize,h.lsize,h.rsize,
    ?_,h.heads,h.parents,h.rest⟩
  intro x
  rw [assign_read h]
  by_cases e : x = b
  · subst x; simp [Family.paired,address,slot_raw]
  simp [Family.paired,e]

def tip (z : (ℕ × Change.Plan) × Book) : Run ℕ :=
  branch (Cost.eq z.1.2.tip 0)
    (fun _ => Cost.bind (Cost.read z.2.ports z.1.1 0) fun i =>
      Cost.bind (Cost.read z.2.rows i (0,0,0)) fun r => ret r.2.1)
    (fun _ => ret z.1.2.tip)

theorem tip_checked : Expr Bit tip := by certify_cost

theorem tip_cost (b : ℕ) (d : Change.Plan) (q : Book) : (tip ((b,d),q)).2 ≤ 6 := by
  by_cases e : d.tip = 0 <;> simp [tip,branch,Cost.eq,e,Cost.read,Cost.bind,ret]

theorem tip_val (h : q.Stores f) (v : f.Available b d y) :
    (tip ((num b,d),q)).1 = num y := by
  by_cases e : d.tip = 0
  · rw [Family.Available,ite_eq_left e] at v
    obtain ⟨i,hi,p,lab⟩ := v
    have top : q.port (num b) = Tree.capacity n m+i := by rw [h.top,p]; rfl
    simp only [tip,branch,Cost.eq,decide_eq_true e,ite_true,Cost.read,Cost.bind,ret]
    change (q.row (q.port (num b))).2.1 = _
    rw [top,h.heads _ hi,header,lab]
  rw [Family.Available,ite_eq_right e] at v
  simp [tip,branch,Cost.eq,e,ret,v]

end GMP.Search.Cuts.Book
