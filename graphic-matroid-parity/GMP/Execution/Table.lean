import GMP.Execution.Sparse

/-! # Preserving the physical representation and all events -/

namespace GMP.Execution

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

namespace Table

variable {s : Sparse} {a : Backing}

def make (n : ℕ) : Log Sparse :=
  join (op .arithmetic (3*n)) fun _ =>
  (⟨n,fun _ => 0,fun _ _ => rfl⟩,[.assign,.arithmetic,.assign,.assign])

def read (x : Sparse × ℕ) : Log ℕ := (x.1.value x.2,getLog)

def write (x : Sparse × ℕ × ℕ) : Log Sparse :=
  choose (op .compare (decide (x.2.1 < x.1.size)))
    (fun _ => (x.1.changed x.2.1 x.2.2,putLog))
    (fun _ => pureVal x.1)

theorem make_eq (n : ℕ) : erase (make n) = Sparse.reserve n := rfl

theorem read_eq (x : Sparse × ℕ) : erase (read x) = Sparse.probe x := rfl

theorem write_eq (x : Sparse × ℕ × ℕ) : erase (write x) = Sparse.setAt x := by
  rw [write,erase_choose]
  rfl

/-- All unused physical cells can start with arbitrary contents. -/
theorem realizes_make (n : ℕ) (cells : Array ℕ) (length : cells.size = 3*n) :
    Sparse.Models (make n).1 (n,0,cells) := Sparse.models_fresh n cells length

theorem realizes_read (h : Sparse.Models s a) (i : ℕ) :
    get a.2 i = read (s,i) := by
  refine Prod.ext ?_ (get_log _ _)
  exact congrArg (fun z : Run ℕ => z.1) ((get_eq a.2 i).trans (h.read i))

theorem realizes_write (h : Sparse.Models s a) (i v : ℕ) :
    Sparse.Models (write (s,i,v)).1 (edit (a,i,v)).1 ∧
      (edit (a,i,v)).2 = (write (s,i,v)).2 := by
  constructor
  · rw [← erase_val (write _),write_eq,← erase_val (edit _),edit_eq]
    exact (h.write i v).1
  unfold edit write
  by_cases b : i < s.size
  · simp only [choose,op,h.1,b,decide_true,ite_true,carry,put_log]
  simp only [choose,op,h.1,b,decide_false,Bool.false_eq_true,ite_false,pureVal]

end Table

end GMP.Execution
