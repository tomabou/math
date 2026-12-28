import GMP.Time.Search.Book
import GMP.Time.Search.Graft

/-!
# Computing one path reference

Each callback supplies the names of at most three existing paths and
an optional input index. Inputs are numeric names, never paths. A
single invocation records one gate and its reference. No traversal or
materialization of a past path occurs.
-/

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI Ordered.Input Names
open scoped symmDiff

abbrev Paths := Book × Array ℕ
abbrev Cmd := ℕ × ℕ × ℕ × ℕ × ℕ

namespace Cmd
abbrev dest (e : Cmd) := e.1
abbrev left (e : Cmd) := e.2.1
abbrev right (e : Cmd) := e.2.2.1
abbrev via (e : Cmd) := e.2.2.2.1
abbrev leaf (e : Cmd) := e.2.2.2.2

def copy (z x : ℕ) : Cmd := (z,x,0,0,0)
def pair (z x i : ℕ) : Cmd := (z,x,0,0,i)
def upper (z x y p : ℕ) : Cmd := (z,x,y,p,0)

end Cmd

namespace Paths

def start (z : ℕ × ℕ) : Run Paths :=
  Cost.bind (ret (z.2,z)) fun q =>
  Cost.bind (Cost.frame Book.beginTape q) fun r =>
  Cost.bind (Cost.extend r r.1 0) fun t => ret (t.1.2,t.2)

theorem start_checked : Checked Bit start := by certify_cost [Book.begin_checked]

theorem start_val (m N : ℕ) :
    (start (m,N)).1 = (((m,0),Array.replicate N (0,0,0)),Array.replicate N 0) := rfl

theorem start_cost (m N : ℕ) : (start (m,N)).2 = 6 + 6*N := by
  simp only [start,Cost.bind,ret,Cost.frame,Cost.extend,Cost.alloc,Book.begin_cost]
  omega

def ref (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

def args (a : Array ℕ) (e : Cmd) : Gate :=
  (ref a e.left,if e.right = 0 then e.leaf else ref a e.right,ref a e.via)

def readGate (z : Array ℕ × Cmd) : Run Gate :=
  Cost.bind (Cost.read z.1 z.2.left 0) fun x =>
  Cost.bind (branch (Cost.eq z.2.right 0)
    (fun _ => ret z.2.leaf) (fun _ => Cost.read z.1 z.2.right 0)) fun y =>
  Cost.bind (Cost.read z.1 z.2.via 0) fun p =>
  ret (x,y,p)

theorem read_checked : Expr Bit readGate := by certify_cost

theorem read_val (a : Array ℕ) (e : Cmd) : (readGate (a,e)).1 = args a e := by
  by_cases h : e.right = 0 <;> simp [readGate,Cost.read,Cost.bind,branch,Cost.eq,ret,args,ref,h]

theorem read_cost (a : Array ℕ) (e : Cmd) : (readGate (a,e)).2 ≤ 8 := by
  by_cases h : e.right = 0 <;> simp [readGate,Cost.read,Cost.bind,branch,Cost.eq,ret,h]

def issue (z : Paths × Cmd) : Run Paths :=
  Cost.bind (readGate (z.1.2,z.2)) fun gate =>
  Cost.bind (Cost.frame Book.record ((z.1.2,z.2.dest),z.1.1,gate)) fun q =>
  Cost.edit (q.2.1,q.1.1) q.1.2 q.2.2

theorem issue_checked : Checked Bit issue := by
  certify_cost [read_checked,Book.record_checked]

def install (p : Paths) (e : Cmd) : Paths :=
  (p.1.put (args p.2 e),p.2.setIfInBounds e.dest p.1.next)

theorem issue_val (p : Paths) (e : Cmd) : (issue (p,e)).1 = install p e := by
  simp only [issue,Cost.bind,Cost.frame,Book.record_val,Cost.edit,Cost.write,read_val,install]

theorem issue_cost (p : Paths) (e : Cmd) : (issue (p,e)).2 ≤ 17 := by
  simp only [issue,Cost.bind,Cost.frame,Book.record_cost,Cost.edit,Cost.write]
  have := read_cost p.2 e
  omega

@[simp] theorem install_size (p : Paths) (e : Cmd) :
    (install p e).2.size = p.2.size := Array.size_setIfInBounds ..

theorem install_ref (p : Paths) (e : Cmd) (h : e.dest < p.2.size) (i : ℕ) :
    ref (install p e).2 i = if i = e.dest then p.1.next else ref p.2 i := by
  by_cases eq : i = e.dest
  · subst i
    simp [install,ref,h]
  simp [install,ref,eq,Ne.symm eq]

variable {n m : ℕ} {S : Finset (Node n m)} {L : Node n m → UMP.Selection m}
  {p : Paths} {V : ℕ → UMP.Selection m} {e : Cmd} {x y z r : Node n m}

structure Data (p : Paths) (V : ℕ → UMP.Selection m) (S : Finset (Node n m))
    (L : Node n m → UMP.Selection m) : Prop where
  book : p.1.Good V
  size : p.2.size = Tree.capacity n m
  capacity : p.1.gates.size = Tree.capacity n m
  used : p.1.used ≤ S.card
  null : ref p.2 0 = 0
  ready : ∀ x ∈ S, ref p.2 (num x) < p.1.next
  value : ∀ x ∈ S, V (ref p.2 (num x)) = L x

theorem Data.start (empty : ∀ x ∈ S, L x = ∅) :
    Data (Paths.start (m,Tree.capacity n m)).1 (Book.base m) S L := by
  refine ⟨Book.begin_good _ _,?_,?_,Nat.zero_le _,?_,?_,?_⟩
  · simp [start_val]
  · simp [start_val,Book.gates]
  · simp [start_val,ref,Array.getElem?_replicate]; split <;> simp
  · intro x _
    simp [start_val,ref,Book.next,Book.labels,Book.used,bound]
  · intro x hx
    simp [start_val,ref,empty _ hx,bound]

theorem Data.space (h : Data p V S L) : p.1.used < p.1.gates.size := by
  rw [h.capacity]
  apply h.used.trans_lt
  have hc : S.card ≤ Fintype.card (Node n m) := Finset.card_le_univ S
  rw [Names.width] at hc
  unfold Tree.capacity
  omega

structure Uses (S : Finset (Node n m)) (L : Node n m → UMP.Selection m) (e : Cmd)
    (z : Node n m) (w : UMP.Selection m) : Prop where
  dest : e.dest = num z
  valid : ∀ ⦃p V D R⦄, Data p V D R → S ⊆ D → (∀ x ∈ S, R x = L x) →
    Tape.earlier p.1.next (args p.2 e) ∧ Tape.combine V (args p.2 e) = w

theorem Data.install (h : Data p V S L) {w : UMP.Selection m}
    (fresh : z ∉ S) (good : Uses S L e z w) :
    Data (Paths.install p e) (p.1.push V (args p.2 e)) (insert z S) (Function.update L z w) := by
  have addr : e.dest < p.2.size := by rw [good.dest,h.size]; exact bound _
  have proof := good.valid h (Finset.Subset.refl _) (fun _ _ => rfl)
  have book := h.book.put h.space proof.1
  refine ⟨book,(install_size _ _).trans h.size,?_,?_,?_,?_,?_⟩
  · exact (Book.put_size _ _).trans h.capacity
  · rw [Finset.card_insert_of_notMem fresh]
    exact Nat.succ_le_succ h.used
  · rw [install_ref p e addr,good.dest,ite_eq_right (positive _).ne,h.null]
  · intro x hx
    change ref (Paths.install p e).2 _ < (p.1.put _).next
    simp only [install_ref p e addr,good.dest,Book.put_next,Names.injective.eq_iff]
    split
    · omega
    · next ne =>
      exact (h.ready x ((Finset.mem_insert.mp hx).resolve_left ne)).trans (Nat.lt_succ_self _)
  · intro x hx
    simp only [install_ref p e addr,good.dest,Names.injective.eq_iff]
    split
    · next eq => rw [Book.push_new,eq,Function.update_self,proof.2]
    · next ne =>
      have old := (Finset.mem_insert.mp hx).resolve_left ne
      rw [Book.push_old (h.ready x old),Function.update_of_ne ne,h.value x old]

end Paths
end GMP.Search.Routes

