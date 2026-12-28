import GMP.Execution.Code

/-!
# Keeping many sparse owners in an array

The proof pairs each logical sparse array with a base and the actual
contents of a slice. The working program exchanges just three indices.
A permutation certificate accounts for the slices, including inactive
cells, across a successful or unsuccessful exchange. A subsequent edit
changes only the slice that was taken out.
-/

namespace GMP.Execution.Rack

open GMP.Cost ScalarTrace

abbrev Descriptor := ℕ × ℕ × ℕ

/-- Proof data for one occupied range. The third component of `physical`
is the storage in that range. It stays outside the descriptor array. -/
structure Owner where
  logical : Sparse
  base : ℕ
  physical : Backing
  size : physical.2.2.size = 3*physical.1
  valid : Sparse.Models logical physical

def Owner.head (x : Owner) : Descriptor := (x.base,x.physical.1,x.physical.2.1)
def limit (x : Owner) := x.base + 3*x.physical.1
def Apart (x y : Owner) := limit x ≤ y.base ∨ limit y ≤ x.base

structure Valid (p : ℕ) (l : List Owner) : Prop where
  below : ∀ x ∈ l, limit x ≤ p
  separate : l.Pairwise Apart

variable {p : ℕ} {l : List Owner} {x : Owner}

theorem initial (p : ℕ) : Valid p [] := ⟨by simp, .nil⟩

theorem Valid.perm {m : List Owner} (h : Valid p l) (e : m.Perm l) : Valid p m :=
  ⟨fun a ha => h.below a (e.subset ha),
    (List.Perm.pairwise_iff (R := Apart) (fun r => Or.symm r) e).mpr h.separate⟩

def fresh (p n : ℕ) (cells : Array ℕ) (len : cells.size = 3*n) : Owner :=
  ⟨(Table.make n).1,p,(n,0,cells),len,Table.realizes_make n cells len⟩

theorem Valid.reserve (h : Valid p l) (n : ℕ) (cells : Array ℕ)
    (len : cells.size = 3*n) : Valid (p+3*n) (fresh p n cells len :: l) := by
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le_rfl
    exact (h.below y hy).trans (Nat.le_add_right _ _)
  · exact List.pairwise_cons.mpr ⟨fun y hy => .inr (h.below y hy),h.separate⟩

def switch (l : List Owner) (x : Owner) (i : ℕ) : List Owner × Owner :=
  if h : i < l.length then (l.set i x,l[i]) else (l,x)

theorem conserved (l : List Owner) (x : Owner) (i : ℕ) :
    let r := switch l x i
    (r.2 :: r.1).Perm (x :: l) := by
  by_cases e : i < l.length
  · have h := List.set_set_perm (as := x :: l) (i := 0) (j := i+1) (by simp) (by simpa)
    simpa [switch,e] using h
  simp [switch,e]

theorem Valid.exchange (h : Valid p (x::l)) (i : ℕ) :
    let r := switch l x i
    Valid p (r.2 :: r.1) := h.perm (conserved l x i)

theorem Valid.append (h : Valid p (x::l)) : Valid p (l ++ [x]) := by
  apply h.perm
  simp

private theorem sameSize (x : Owner) (i v : ℕ) :
    let z := (Table.edit (x.physical,i,v)).1
    z.1 = x.physical.1 ∧ z.2.2.size = 3*z.1 := by
  rw [← erase_val (Table.edit _),Table.edit_eq]
  by_cases h : i < x.physical.1
  · simp [Sparse.update,Cost.lt,Cost.branch,h,Cost.frame,GMP.Structures.Raw.put_eq,
      GMP.Structures.Raw.store,x.size]
  simp [Sparse.update,Cost.lt,Cost.branch,h,Cost.ret,x.size]

def put (x : Owner) (i v : ℕ) : Owner :=
  ⟨(Table.write (x.logical,i,v)).1,x.base,(Table.edit (x.physical,i,v)).1,
    (sameSize x i v).2,(Table.realizes_write x.valid i v).1⟩

theorem sameWrite (x : Owner) (i v : ℕ) :
    Table.write (x.logical,i,v) =
      ((put x i v).logical,(Table.edit (x.physical,i,v)).2) :=
  Prod.ext rfl (Table.realizes_write x.valid i v).2.symm

theorem sameRead (x : Owner) (i : ℕ) :
    Table.read (x.logical,i) = Table.get x.physical.2 i :=
  (Table.realizes_read x.valid i).symm

theorem Valid.edit (h : Valid p (x::l)) (i v : ℕ) : Valid p (put x i v::l) := by
  have cap : limit (put x i v) = limit x :=
    congrArg (fun n => x.base + 3*n) (sameSize x i v).1
  constructor
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact cap.le.trans (h.below _ (List.mem_cons_self ..))
    exact h.below _ (List.mem_cons_of_mem _ hy)
  obtain ⟨prev,rest⟩ := List.pairwise_cons.mp h.separate
  refine List.pairwise_cons.mpr ⟨?_,rest⟩
  intro y hy
  rw [Apart,cap]
  exact prev y hy

section
variable {F X : Type} [Field F] [DecidableEq F]

def words (f : Owner → X) (l : List Owner) := (l.map f).toArray

def swapLog (i n : ℕ) : List Event :=
  [.load,.compare,.guard] ++
    if i < n then [.load,.load,.load,.store,.store,.store] else []

theorem exchange (f : Owner → X) (d : Format F true X) (hd : d.width = 3)
    (l : List Owner) (x : Owner) (i : ℕ) :
    let r := switch l x i
    (Code.exchange d).eval (i,words f l,f x) =
      ((words f r.1,f r.2),swapLog i l.length) := by
  by_cases hi : i < l.length
  · simp only [Code.eval,replace,words,List.size_toArray,List.length_map,hi,↓reduceDIte,
      Format.access_eq,hd,switch,List.map_set,List.getElem_toArray,List.getElem_map,swapLog,
      ↓reduceIte]
    have eq : ((l.map f).toArray.set i (f x) (by simpa)) = ((l.map f).set i (f x)).toArray :=
      Array.toList_inj.mp (by simp)
    rw [eq]
    rfl
  simp [Code.eval,replace,words,switch,hi,swapLog]

theorem append (f : Owner → X) (d : Format F true X) (hd : d.width = 3)
    (l : List Owner) (x : Owner) :
    (Code.append d).eval (words f l,f x) =
      (words f (l ++ [x]),[.load,.store,.store,.store,.arithmetic,.store]) := by
  have eq : (words f l).push (f x) = words f (l ++ [x]) :=
    Array.toList_inj.mp (by simp [words])
  simp only [Code.eval,ScalarTrace.extend,Format.access_eq,hd,eq]
  rfl

def layout (F : Type) : Format F true Descriptor := .pair .index (.pair .index .index)

/-- The logical and physical arrays make exactly the same sequence
of scalar accesses, for every address and any old contents. -/
theorem same (F : Type) [Field F] [DecidableEq F] (l : List Owner) (x : Owner) (i : ℕ) :
    let r := switch l x i
    (Code.exchange (.sparse : Format F true Sparse)).eval
      (i,words Owner.logical l,x.logical) =
        ((words Owner.logical r.1,r.2.logical),swapLog i l.length) ∧
    (Code.exchange (layout F)).eval (i,words Owner.head l,x.head) =
        ((words Owner.head r.1,r.2.head),swapLog i l.length) :=
  ⟨exchange Owner.logical .sparse rfl l x i,exchange Owner.head (layout F) rfl l x i⟩

end

end GMP.Execution.Rack


