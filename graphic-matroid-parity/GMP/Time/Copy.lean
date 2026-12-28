import GMP.Time.Checked

/-!
# Copying an array is an indexed loop

The allocation charge is expanded as a fresh consecutive write at
each iteration. Copy then uses one read and one write per position.
Both the output and the exact number of primitive operations follow
from the same recursive equations as for all other procedures.
-/

namespace GMP.Cost

variable {F Y : Type} [Field F] [DecidableEq F]

theorem alloc_loop (n : ℕ) (d : Y) :
    alloc n d = loop n (fun _ a => (a.push d,1)) #[] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop_succ,← ih]
    simp only [alloc,Array.replicate_succ,Prod.mk.injEq,true_and]
    omega

abbrev CopyState (Y : Type) := (Array Y × ℕ) × Array Y

def copyCell (d : Y) (i : ℕ) (s : CopyState Y) : Run (CopyState Y) :=
  bind (read s.1.1 i d) (fun y => edit s i y)

def copyLoop (d : Y) (s : CopyState Y) : Run (Array Y) :=
  let z := loop s.1.2 (copyCell d) s
  (z.1.2,z.2)

def copy (d : Y) (a : Array Y) : Run (Array Y) :=
  bind (size a) (fun n => bind (extend (a,n) n d) (copyLoop d))

theorem copyCell_checked (scalar : Scalar F Y) (d : Y) :
    Checked F (fun z : ℕ × CopyState Y => copyCell d z.1 z.2) := by
  apply Checked.bind (p := fun z : ℕ × CopyState Y => read z.2.1.1 z.1 d)
    (q := fun z : (ℕ × CopyState Y) × Y => edit z.1.2 z.1.1 z.2)
  · exact .read scalar (.fst (.fst (.snd .arg))) (.fst .arg) (.lit scalar d)
  exact .update scalar (.comp .fst .snd) (.fst (.fst .arg)) (.snd .arg)

theorem copyLoop_checked (scalar : Scalar F Y) (d : Y) :
    Checked F (copyLoop d) := by
  have h := Checked.loop (n := fun s : CopyState Y => s.1.2)
    (.snd (.fst .arg)) (copyCell_checked scalar d)
  exact .output h .snd

theorem copy_checked (scalar : Scalar F Y) (d : Y) : Checked F (copy d) := by
  apply Checked.bind (p := fun a : Array Y => size a)
    (q := fun z : Array Y × ℕ => bind (extend z z.2 d) (copyLoop d))
  · exact .size .arg
  exact .pipe (.extend scalar (.snd .arg) (.lit scalar d)) (copyLoop_checked scalar d)

private theorem copy_prefix (a : Array Y) (d : Y) (n : ℕ) (h : n ≤ a.size) :
    let z := loop n (copyCell d) ((a,a.size),Array.replicate a.size d)
    z.1.1 = (a,a.size) ∧ z.1.2.size = a.size ∧ z.2 = 1 + 5*n ∧
      ∀ j, j < n → z.1.2[j]? = a[j]? := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨val,len,cost,prior⟩ := ih (by omega)
    rw [loop_succ]
    simp only [copyCell,bind,read,edit,write,val,Array.size_setIfInBounds,len,cost,
      true_and]
    refine ⟨by omega,?_⟩
    intro j hj
    rw [Array.getElem?_setIfInBounds]
    by_cases eq : n = j
    · subst j
      simp [len,show n < a.size by omega]
    simp only [eq,ite_false]
    exact prior j (by omega)

theorem copy_eq (a : Array Y) (d : Y) :
    copy d a = (a,5+8*a.size) := by
  obtain ⟨_,len,cost,h⟩ := copy_prefix a d a.size le_rfl
  simp only [copy,bind,size,extend,alloc,copyLoop,Prod.mk.injEq]
  constructor
  · apply Array.ext_getElem?
    intro i
    by_cases hi : i < a.size
    · exact h i hi
    rw [Array.getElem?_eq_none (by rw [len]; omega),Array.getElem?_eq_none (by omega)]
  rw [cost]
  omega

/-- The procedure is independent of the number of input cells. -/
def copyRoutine (scalar : Scalar F Y) (d : Y) : Routine F (Array Y) (Array Y) :=
  ⟨copy d,copy_checked scalar d⟩

end GMP.Cost
