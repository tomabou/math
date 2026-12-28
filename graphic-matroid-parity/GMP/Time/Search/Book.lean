import GMP.Time.Search.Projection
import GMP.Graphic.Pivot
import GMP.Structures.Auto

/-!
# A linear gate tape with constant-time appends

The allocation is made once. The unallocated suffix consists entirely
of harmless zero gates. Reads, including a later full backward sweep,
therefore need no special convention for a partly filled tape.
-/

namespace GMP.Search.Routes

open GMP.Shell GMP.Cost GMP.Graphic
open scoped symmDiff

abbrev Book := (ℕ × ℕ) × Array Gate

namespace Book

abbrev labels (b : Book) := b.1.1
abbrev used (b : Book) := b.1.2
abbrev gates (b : Book) := b.2
abbrev next (b : Book) := b.labels + 1 + b.used

def beginTape (z : ℕ × ℕ) : Run Book :=
  Cost.bind (Cost.extend z z.2 (0,0,0)) fun t =>
  ret ((t.1.1,0),t.2)

theorem begin_checked : Checked Bit beginTape := by certify_cost

theorem begin_cost (m n : ℕ) : (beginTape (m,n)).2 = 1 + 3*n + 1 := rfl

def record (z : Book × Gate) : Run (Book × ℕ) :=
  Cost.bind (Cost.add z.1.used 1) fun u =>
  Cost.bind (Cost.add z.1.labels u) fun id =>
  Cost.bind (Cost.edit (((z.1.labels,u),id),z.1.gates) z.1.used z.2) fun t =>
  ret ((t.1.1,t.2),t.1.2)

theorem record_checked : Checked Bit record := by certify_cost

theorem record_cost (b : Book) (e : Gate) : (record (b,e)).2 = 6 := rfl

def put (b : Book) (e : Gate) : Book :=
  ((b.labels,b.used+1),b.gates.setIfInBounds b.used e)

theorem record_val (b : Book) (e : Gate) : (record (b,e)).1 = (put b e,b.next) := by
  simp only [record,Cost.bind,Cost.add,Cost.edit,Cost.write,ret,put,next]
  congr 1
  omega

@[simp] theorem put_labels (b : Book) (e : Gate) : (put b e).labels = b.labels := rfl

@[simp] theorem put_used (b : Book) (e : Gate) : (put b e).used = b.used + 1 := rfl

@[simp] theorem put_size (b : Book) (e : Gate) : (put b e).gates.size = b.gates.size :=
  Array.size_setIfInBounds ..

@[simp] theorem put_next (b : Book) (e : Gate) : (put b e).next = b.next + 1 := by
  simp only [next,put_labels,put_used,Nat.add_assoc]

theorem put_gate (b : Book) (e : Gate) (i : ℕ) (space : b.used < b.gates.size) :
    Tape.gate (put b e).gates i = if i = b.used then e else Tape.gate b.gates i := by
  by_cases eq : i = b.used
  · subst i
    simp [put,Tape.gate,space,gates,used] at *
  simp [put,Tape.gate,gates,used] at *
  grind

variable {m : ℕ} {b : Book} {V : ℕ → Finset (Fin m)} {e : Gate}

structure Good (b : Book) (V : ℕ → Finset (Fin m)) : Prop where
  labels : b.labels = m
  space : b.used ≤ b.gates.size
  valid : Tape.Valid b.gates V
  spare : ∀ i, b.used ≤ i → i < b.gates.size → Tape.gate b.gates i = (0,0,0)

def base (m i : ℕ) : Finset (Fin m) := Finset.univ.filter (fun j => j.val+1 = i)

@[simp] theorem base_zero (m : ℕ) : base m 0 = ∅ := by ext; simp [base]

@[simp] theorem base_leaf (p : Fin m) : base m (p.val+1) = {p} := by
  ext
  simp [base,Fin.ext_iff]

theorem begin_good (m n : ℕ) : Good (beginTape (m,n)).1 (base m) := by
  have spare : ∀ i < n, Tape.gate (Array.replicate n (0,0,0)) i = (0,0,0) := by
    intro i hi
    simp [Tape.gate,hi]
  change Good ((m,0),Array.replicate n (0,0,0)) (base m)
  refine ⟨rfl,Nat.zero_le _,⟨base_zero _,base_leaf,?_,?_⟩,?_⟩
  · intro j hj
    simp only [gates,Array.size_replicate] at hj
    simp only [gates,spare j hj,Tape.earlier]
    omega
  · intro j hj
    simp only [gates,Array.size_replicate] at hj
    simp only [gates,spare j hj,Tape.combine,base_zero,empty_left]
    ext p
    simp [base]
    omega
  · intro i _ hi
    exact spare i (by simpa [gates] using hi)

def push (b : Book) (V : ℕ → Finset (Fin m)) (e : Gate) :=
  Function.update V b.next (Tape.combine V e)

@[simp] theorem push_new : push b V e b.next = Tape.combine V e := by simp [push]

theorem push_old {i : ℕ} (hi : i < b.next) : push b V e i = V i := by
  simp [push,hi.ne]

theorem push_combine {q : Gate} (h : Tape.earlier b.next q) :
    Tape.combine (push b V e) q = Tape.combine V q := by
  rw [Tape.combine,push_old h.1,push_old h.2.1,push_old h.2.2]
  rfl

theorem Good.put (h : Good b V) (space : b.used < b.gates.size) (ready : Tape.earlier b.next e) :
    Good (Book.put b e) (push b V e) := by
  have less (j : ℕ) (hj : j < b.gates.size) :
      Tape.earlier b.next (Tape.gate b.gates j) := by
    by_cases early : j < b.used
    · obtain ⟨u,v,w⟩ := h.valid.acyclic j hj
      simp only [next,h.labels,Tape.earlier]
      omega
    rw [h.spare _ (Nat.le_of_not_gt early) hj]
    simp only [next,Tape.earlier]
    omega
  refine ⟨h.labels,by simpa using space,⟨?_,?_,?_,?_⟩,?_⟩
  · rw [push_old (by unfold next; omega),h.valid.empty]
  · intro p
    rw [push_old (by unfold next; rw [h.labels]; omega),h.valid.label]
  · intro j hj
    rw [put_size] at hj
    rw [put_gate b e _ space]
    split
    · next eq => simpa only [eq,next,h.labels] using ready
    exact h.valid.acyclic j hj
  · intro j hj
    rw [put_size] at hj
    rw [put_gate b e _ space]
    split
    · next eq =>
      rw [show m+1+j = b.next from by rw [eq,next,h.labels],push_new,push_combine ready]
    · next ne =>
      have diff : m+1+j ≠ b.next := by rw [next,h.labels]; omega
      rw [push_combine (less j hj),push,Function.update_of_ne diff,h.valid.value j hj]
  · intro i hi hmax
    rw [put_size] at hmax
    rw [put_used] at hi
    rw [put_gate b e _ space,ite_eq_right (by omega),h.spare i (by omega) hmax]

end Book
end GMP.Search.Routes

