import GMP.Time.Search.Relabel

/-!
# Exchanging the references of two classes

The two member arrays are removed from the dictionary before either
array is read. On return the smaller slot stays empty.
-/

namespace GMP.Search.Union

open GMP.Cost GMP.Graphic

def take (z : ℕ × Bags) : Run (Bags × Cells) :=
  Cost.bind (Cost.newArray ()) fun r => Cost.exchangeCell (z.1,z.2,r)

def put (z : ℕ × Bags × Cells) : Run Bags :=
  Cost.bind (Cost.exchangeCell z) fun r => ret r.1

theorem take_checked : Checked Bit take := by
  have su : Scalar Bit Unit := .unit
  change Checked Bit take
  certify_cost [ref_create,bag_swap]
theorem put_checked : Checked Bit put := by certify_cost [bag_swap]

theorem take_eq (a : Bags) (i : ℕ) (hi : i < a.size) :
    take (i,a) = ((a.setIfInBounds i #[],items a i),9) := by
  simp [take,Cost.bind,Cost.exchangeCell,Cost.newArray,hi,items,Array.setIfInBounds]

theorem put_eq (a : Bags) (x : Cells) (i : ℕ) (hi : i < a.size) :
    put (i,a,x) = (a.setIfInBounds i x,6) := by
  simp [put,Cost.bind,Cost.exchangeCell,ret,hi,Array.setIfInBounds]

theorem items_write (a : Bags) (i : ℕ) (x : Cells) (j : ℕ) (hj : j < a.size) :
    items (a.setIfInBounds i x) j = if j = i then x else items a j := by
  by_cases e : j = i
  · subst i; simp [items,hj]
  simp [items,e,Ne.symm e]

abbrev Data := Cells × Cells × Bags

namespace Data
abbrev reps (z : Data) := z.1
abbrev names (z : Data) := z.2.1
abbrev bags (z : Data) := z.2.2
def rep (z : Data) (i : ℕ) := elt z.reps i
def tag (z : Data) (i : ℕ) := elt z.names i
def root (z : Data) (i : ℕ) := z.tag (z.rep i)
def bag (z : Data) (i : ℕ) := items z.bags i
def count (z : Data) (i : ℕ) := (z.bag i).size
def volume (z : Data) (i : ℕ) := z.count (z.rep i)
end Data

abbrev Extracted := (ℕ × ℕ) × Data × Cells × Cells

def gather (z : Extracted) : Run Data :=
  Cost.bind (Cost.frame transfer ((z.1.2,z.2.1.2),z.2.2.1,(z.1.1,z.2.1.1),z.2.2.2))
    fun u =>
  Cost.bind (Cost.edit ((u.2,u.1.2.2),u.1.2.1) u.2.1.1 u.1.1) fun v =>
  Cost.bind (Cost.frame put ((v.1.1.1.2,v.2),v.1.1.1.1,v.1.2,v.1.1.2)) fun p =>
  ret (p.1.1,p.1.2,p.2)

theorem gather_checked : Checked Bit gather := by certify_cost [transfer_checked,put_checked]

def combined (b k : ℕ) (d : Data) (s a : Cells) : Data :=
  (changed b s.toList d.1,d.2.1.setIfInBounds b k,d.2.2.setIfInBounds b (a++s))

theorem gather_eq (b k : ℕ) (d : Data) (s a : Cells) (hb : b < d.bags.size) :
    gather ((b,k),d,s,a) = (combined b k d s a,15+10*s.size) := by
  simp only [gather,Cost.frame,transfer_eq,Cost.bind,Cost.edit,Cost.write,put_eq _ _ b hb,
    combined,ret,Prod.mk.injEq,true_and]
  omega

def loose (d : Data) (i j : ℕ) : Data :=
  (d.1,d.2.1,(d.bags.setIfInBounds i #[]).setIfInBounds j #[])

abbrev Work := (ℕ × ℕ × ℕ) × Data × Cells × Cells

def openBags (z : (ℕ × ℕ × ℕ) × Data) : Run Work :=
  Cost.bind (Cost.frame take ((z.1,z.2.1,z.2.2.1),z.1.1,z.2.2.2)) fun v =>
  Cost.bind (Cost.frame take ((v.1,v.2.2),v.1.1.2.1,v.2.1)) fun w =>
  ret (w.1.1.1,(w.1.1.2.1,w.1.1.2.2,w.2.1),w.1.2,w.2.2)

theorem openBags_checked : Checked Bit openBags := by certify_cost [take_checked]

theorem openBags_eq (i j k : ℕ) (d : Data) (hi : i < d.bags.size) (hj : j < d.bags.size)
    (ne : i ≠ j) :
    openBags ((i,j,k),d) = (((i,j,k),loose d i j,d.bag i,d.bag j),20) := by
  have lt : j < (d.bags.setIfInBounds i #[]).size := by simpa
  simp only [openBags,Cost.frame,take_eq _ _ hi,Cost.bind,take_eq _ _ lt,
    items_write _ _ _ _ hj,ite_eq_right (Ne.symm ne),ret]
  rfl

end GMP.Search.Union
