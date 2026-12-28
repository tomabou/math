import GMP.Structures.RawProof

/-!
# Compiling sparse array accesses into ordinary scalar operations

There are three physical indices per logical key. Inactive positions
can contain any values. No assumption is made about the initial storage
other than its size. In particular the address reservation does not
initialize the keys, their inverse positions, or the data cells.
-/

namespace GMP.Cost.Sparse

open GMP.Structures

variable {F : Type} [Field F] [DecidableEq F]
variable {s : Sparse} {a : Backing}

/-- Read a value only after validating the dense list round trip.
The out-of-range convention follows from the same invariant. -/
def lookup (q : Backing × ℕ) := Raw.peek q.1.2 q.2

def update (q : Backing × ℕ × ℕ) :=
  branch (Cost.lt q.2.1 q.1.1)
    (fun _ => frame (fun z : Raw.State × ℕ × ℕ => Raw.put z.1 z.2.1 z.2.2)
      (q.1.1,q.1.2,q.2))
    (fun _ => ret q.1)

theorem lookup_checked : Expr F lookup := by
  have v : View F (fun z : Backing × ℕ => (z.1.2,z.2)) :=
    .pair (.snd (.fst .arg)) (.snd .arg)
  have call := Expr.input v (Raw.peek_checked (F := F))
  exact call

theorem update_checked : Checked F update := by
  have p := Raw.put_checked (F := F)
  change Checked F update
  apply Checked.branch (.idx .lt (.fst (.snd .arg)) (.fst (.fst .arg)))
  · have m : Move F (fun q : Backing × ℕ × ℕ => (q.1.1,q.1.2,q.2)) := by certify_cost
    exact .input m (.frame p)
  exact .value .fst

theorem models_fresh (n : ℕ) (a : Array ℕ) (h : a.size = 3*n) :
    Models (reserve n).1 (n,0,a) :=
  ⟨rfl,Raw.start_valid h.ge,Raw.start_empty a⟩

theorem Models.read (h : Models s a) (i : ℕ) :
    lookup (a,i) = probe (s,i) := by
  rw [lookup,Raw.peek_eq,h.2.2]
  rfl

theorem Models.write (h : Models s a) (i v : ℕ) :
    Models (setAt (s,i,v)).1 (update (a,i,v)).1 ∧
      (update (a,i,v)).2 = (setAt (s,i,v)).2 := by
  by_cases b : i < s.size
  · obtain ⟨valid,cell,cost⟩ := h.2.1.write_spec b v
    simp only [setAt,update,Cost.lt,h.1,b,decide_true,branch,ite_true,frame,cost]
    refine ⟨⟨rfl,valid,?_⟩,trivial⟩
    intro j
    exact (cell j).trans (by simp only [h.2.2,changed_value,b,and_true])
  simp only [setAt,update,Cost.lt,h.1,b,decide_false,branch,Bool.false_eq_true,ite_false,ret]
  exact ⟨h,trivial⟩

theorem reserve_checked : Checked F reserve := .fresh models_fresh

theorem probe_checked : Expr F probe :=
  .sparseRead lookup_checked (fun _ _ h => h.read)

theorem setAt_checked : Checked F setAt :=
  .sparseWrite update_checked (fun _ _ h => h.write)

@[simp] theorem reserve_size (n : ℕ) : (reserve n).1.size = n := rfl
@[simp] theorem reserve_value (n i : ℕ) : (reserve n).1.value i = 0 := rfl
@[simp] theorem reserve_cost (n : ℕ) : (reserve n).2 = 6 := rfl

theorem probe_eq (s : Sparse) (i : ℕ) : probe (s,i) = (s.value i,24) := rfl

@[simp] theorem size_setAt (s : Sparse) (i v : ℕ) : (setAt (s,i,v)).1.size = s.size := by
  by_cases h : i < s.size <;> simp [setAt,Cost.lt,branch,h,ret]

theorem value_setAt {s : Sparse} {i : ℕ} (h : i < s.size) (v j : ℕ) :
    (setAt (s,i,v)).1.value j = if i = j then v else s.value j := by
  simp [setAt,Cost.lt,branch,h]

theorem cost_setAt {s : Sparse} {i : ℕ} (h : i < s.size) (v : ℕ) :
    (setAt (s,i,v)).2 = 36 := by simp [setAt,Cost.lt,branch,h]

theorem bound_setAt (s : Sparse) (i v : ℕ) : (setAt (s,i,v)).2 ≤ 36 := by
  by_cases h : i < s.size <;> simp [setAt,Cost.lt,branch,h,ret]

end GMP.Cost.Sparse
