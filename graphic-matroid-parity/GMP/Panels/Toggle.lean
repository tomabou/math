import GMP.Panels.Ask

/-!
# Applying the realized choice to the output mask

A fixed table assigns an input label or a sentinel to each global
position. Exactly one slot of a real selected pair bears its label.
We apply each slot by two lookups and one scalar update. The updates
are made in increasing depth order on the realized, current stack.
-/

namespace GMP.Panels.Stack

open GMP.Cost

abbrev Labels := Array ℕ
abbrev Mask := Array Bool
abbrev Output := Labels × Mask
abbrev Recording := (ℕ × Buffer) × Output

def flip (p : Output × ℕ) : Run Output :=
  Cost.bind (size p.1.2) fun sentinel =>
  Cost.bind (read p.1.1 p.2 sentinel) fun j =>
  Cost.bind (read p.1.2 j false) fun old =>
  Cost.bind (neg old) fun new =>
  edit p.1 j new

def record (d : ℕ) (p : Recording) : Run Recording :=
  Cost.bind (read p.1.2 d (0,0)) fun pair =>
  Cost.bind (frame flip ((p.1,pair.2),p.2,pair.1)) fun t =>
  frame flip (t.1.1,t.2,t.1.2)

def all (p : Recording) : Run (Buffer × Output) :=
  let z := loop p.1.1 record p
  ((z.1.1.2,z.1.2),z.2)

def annotate (p : Recording) : Run (Buffer × Output) :=
  Cost.bind (add p.1.1 1) fun count =>
  all ((count,p.1.2),p.2)

theorem flip_checked : Checked Bit flip := by certify_cost

theorem record_checked : Checked Bit (fun t : ℕ × Recording => record t.1 t.2) := by
  certify_cost [Checked.frame (W := (ℕ × Buffer) × ℕ) flip_checked,
    Checked.frame (W := ℕ × Buffer) flip_checked]

theorem all_checked : Checked Bit all := by
  have kernel := Checked.loop (n := fun p : Recording => p.1.1)
    (.fst (.fst .arg)) record_checked
  exact .output (q := fun z : Recording => (z.1.2,z.2)) kernel (by certify_cost)

theorem annotate_checked : Checked Bit annotate := by certify_cost [all_checked]

variable {n : ℕ} {a : Buffer} (l : Labels) (m : Mask)

def toggle (i : ℕ) : Mask :=
  let j := l[i]?.getD m.size
  m.setIfInBounds j (!m[j]?.getD false)

/-- Function used only in the proof. All cell operations in the
algorithm are performed by the checked code above. -/
def applyPath : List (Fin n × Fin n) → Mask
  | [] => m
  | (i,j)::xs => toggle l (toggle l (applyPath xs) i.val) j.val

@[simp] theorem toggle_size (i : ℕ) : (toggle l m i).size = m.size :=
  Array.size_setIfInBounds

@[simp] theorem applyPath_size (xs : List (Fin n × Fin n)) :
    (applyPath l m xs).size = m.size := by
  induction xs with
  | nil => rfl
  | cons pair xs ih => simp [applyPath,ih]

theorem flip_eq (i : ℕ) : flip ((l,m),i) = ((l,toggle l m i),9) := rfl

theorem record_eq (d count : ℕ) (i j : ℕ) (entry : a[d]? = some (i,j)) :
    record d ((count,a),l,m) =
      (((count,a),l,toggle l (toggle l m i) j),21) := by
  simp only [record,Cost.bind,Cost.read,entry,Option.getD_some,frame,flip_eq]

theorem loop_eq {xs : List (Fin n × Fin n)} (stored : Stored a xs) (count : ℕ) :
    loop xs.length record ((count,a),l,m) =
      (((count,a),l,applyPath l m xs),1+23*xs.length) := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨i,j⟩ := pair
    obtain ⟨entry,tail⟩ := stored
    rw [List.length_cons,loop_succ,ih tail]
    dsimp only
    rw [record_eq _ _ _ _ _ _ entry]
    simp only [applyPath,Prod.mk.injEq,true_and]
    omega

theorem annotate_eq {i j : Fin n} {xs : List (Fin n × Fin n)}
    (stored : Stored a ((i,j)::xs)) :
    annotate ((xs.length,a),l,m) =
      ((a,l,applyPath l m ((i,j)::xs)),3+23*(xs.length+1)) := by
  have allEntries := loop_eq l m stored (xs.length+1)
  simp only [List.length_cons] at allEntries
  simp only [annotate,Cost.bind,add,all,allEntries,Prod.mk.injEq,true_and]
  omega

end GMP.Panels.Stack
