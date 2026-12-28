import GMP.Time.Search.Meet

/-!
# Stamped stacks for simultaneous climbing

A visit records the current exit, the logical name of its block and the
first time the block was visited by this side of the search. Old marks
are distinguished by a single scalar epoch. Changing epochs requires
neither a table clear nor an allocation.
-/

namespace GMP.Search.Climb

open GMP.Cost GMP.Graphic

abbrev Stamp := ℕ × ℕ × ℕ
abbrev Marks := Array Stamp
abbrev Stack := Array ℕ
abbrev Track := (ℕ × ℕ) × Marks × Stack

namespace Track

abbrev cur (p : Track) := p.1.1
abbrev last (p : Track) := p.1.2
abbrev marks (p : Track) := p.2.1
abbrev stack (p : Track) := p.2.2

def blank : Stamp := (0,0,0)
def mark (p : Track) (b : ℕ) : Stamp := p.marks[b]?.getD blank
def entry (p : Track) (i : ℕ) := p.stack[i]?.getD 0
def beginAt (p : Track) (x : ℕ) : Track := ((x,0),p.2)

abbrev Visit := ℕ × ℕ × ℕ × ℕ × Track

namespace Visit
abbrev epoch (v : Visit) := v.1
abbrev index (v : Visit) := v.2.1
abbrev label (v : Visit) := v.2.2.1
abbrev parent (v : Visit) := v.2.2.2.1
abbrev prev (v : Visit) := v.2.2.2.2
end Visit

def choose (v : Visit) : Run Stamp :=
  Cost.bind (Cost.read v.prev.marks v.label blank) fun old =>
  branch (Cost.eq old.1 v.epoch)
    (fun _ => ret old)
    (fun _ => ret (v.epoch,v.index,v.prev.cur))

theorem choose_checked : Expr Bit choose := by certify_cost

def stamp (p : Track) (e i b : ℕ) :=
  if (p.mark b).1 = e then p.mark b else (e,i,p.cur)

theorem choose_eq (e i b q : ℕ) (p : Track) :
    choose (e,i,b,q,p) = (stamp p e i b,4) := by
  by_cases h : (p.marks[b]?.getD blank).1 = e <;>
    simp [choose,mark,Cost.bind,Cost.read,Cost.eq,branch,ret,stamp,h,
      Visit.prev,Visit.label,Visit.epoch,Visit.index]

def visit (v : Visit) : Run Track :=
  Cost.bind (choose v) fun cell =>
  Cost.bind (Cost.edit (((v.index,v.label,v.parent),v.prev.stack),v.prev.marks)
    v.label cell) fun z =>
  Cost.bind (Cost.edit (((z.1.1.2.2,z.1.1.2.1),z.2),z.1.2)
    z.1.1.1 z.1.1.2.1) fun w =>
  ret (w.1.1,w.1.2,w.2)

theorem visit_checked : Checked Bit visit := by certify_cost [choose_checked]

def put (p : Track) (e i b q : ℕ) : Track :=
  ((q,b),p.marks.setIfInBounds b (p.stamp e i b),p.stack.setIfInBounds i b)

theorem visit_eq (e i b q : ℕ) (p : Track) :
    visit (e,i,b,q,p) = (p.put e i b q,9) := by
  simp only [visit,choose_eq,Cost.bind,Cost.edit,Cost.write,ret,put,
    Visit.prev,Visit.index,Visit.label,Visit.parent]

@[simp] theorem put_marks_size (p : Track) (e i b q : ℕ) :
    (p.put e i b q).marks.size = p.marks.size := Array.size_setIfInBounds ..

@[simp] theorem put_stack_size (p : Track) (e i b q : ℕ) :
    (p.put e i b q).stack.size = p.stack.size := Array.size_setIfInBounds ..

@[simp] theorem put_cur (p : Track) (e i b q : ℕ) : (p.put e i b q).cur = q := rfl

@[simp] theorem put_last (p : Track) (e i b q : ℕ) : (p.put e i b q).last = b := rfl

theorem put_mark (p : Track) (e i b q j : ℕ) (h : b < p.marks.size) :
    (p.put e i b q).mark j = if j = b then p.stamp e i b else p.mark j := by
  by_cases eq : j = b
  · subst j
    simp [put,mark,marks,h] at *
  simp [put,mark,marks,eq,Ne.symm eq]

theorem put_entry (p : Track) (e i b q j : ℕ) (h : i < p.stack.size) :
    (p.put e i b q).entry j = if j = i then b else p.entry j := by
  by_cases eq : j = i
  · subst j
    simp [put,entry,stack,h] at *
  simp [put,entry,stack,eq,Ne.symm eq]

structure Ready (p : Track) (N e : ℕ) : Prop where
  marksSize : p.marks.size = N
  stackSize : p.stack.size = N
  cold : ∀ i, (p.mark i).1 < e

def allocate (N : ℕ) : Run Track :=
  Cost.bind (Cost.extend N N blank) fun q =>
  Cost.bind (Cost.extend q q.1 0) fun r =>
  ret ((0,0),r.1.2,r.2)

theorem allocate_checked : Checked Bit allocate := by certify_cost

theorem allocate_cost (N : ℕ) : (allocate N).2 = 4 + 6*N := by
  simp only [allocate,Cost.extend,Cost.alloc,Cost.bind,ret]
  omega

theorem allocate_ready (N : ℕ) : Ready (allocate N).1 N 1 := by
  simp only [allocate,Cost.extend,Cost.alloc,Cost.bind,ret]
  refine ⟨Array.size_replicate,Array.size_replicate,?_⟩
  intro i
  simp only [mark,marks,Array.getElem?_replicate]
  split <;> simp [blank]

end Track
end GMP.Search.Climb

