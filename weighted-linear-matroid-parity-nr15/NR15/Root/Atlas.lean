import NR15.Root.Enumeration

/-! A persistent leaf address per physical name. Removing a name
shrinks every interval and preserves all saved certificates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A z : Grid F} {s : Shape} {l : Stack} {v t i j d n : ℕ}
  {V : Finset ℕ}

abbrev Atlas (F : Type) := Many.Block F × Mem ℕ
def tree (x : Atlas F) := x.1.1
def width (x : Atlas F) := (tree x).1
def posAt (x : Atlas F) := x.2
def paint (x : Atlas F) := x.1.2

structure Loaded (A : Grid F) (l : Stack) (x : Atlas F) (V : Finset ℕ) : Prop where
  pos : 0 < width x
  bound : ∀ i ∈ V, posAt x i ∈ Ico (width x) (2*width x)
  on : ∀ p ∈ Ico (width x) (2*width x), ∀ i,
    (tree x).2 p = i+1 ↔ i ∈ V ∧ posAt x i = p
  ready : Consistent (tree x) A (paint x) 0 l

variable {x : Atlas F}

theorem Loaded.proper (h : Loaded A l x V) : ProperShape (tree x) := by
  refine ⟨h.pos,?_⟩
  intro p a q b m c
  obtain ⟨i,y⟩ := Nat.exists_eq_succ_of_ne_zero c
  exact ((h.on _ a _).mp (m.trans y)).2.symm.trans ((h.on _ b _).mp y).2

theorem Loaded.norm (h : Loaded A l x V) (p : v ∈ nodes (width x)) :
    Norm A (support l) (part (tree x) v) (paint x v) :=
  h.ready.norm h.proper p

theorem Loaded.root (h : Loaded A l x V) : part (tree x) 1 = V := by
  ext i
  rw [mem_part]
  constructor
  · rintro ⟨p,b,_,t⟩
    exact ((h.on p b i).mp t).1
  intro m
  have d := h.bound i m
  exact ⟨_,d,.root _ (h.pos.trans_le (mem_Ico.mp d).1),(h.on _ d _).mpr ⟨m,rfl⟩⟩

def change (A : Grid F) (l : Stack) (x : Atlas F) (p code : ℕ) : Atlas F :=
  let s := edit (tree x) p code
  ((s,repair s A l (paint x) p),if code = 0 then posAt x else store (posAt x) (code-1) p)

def add (A : Grid F) (l : Stack) (x : Atlas F) (p i : ℕ) := change A l x p (i+1)
def del (A : Grid F) (l : Stack) (x : Atlas F) (i : ℕ) := change A l x (posAt x i) 0

@[simp] theorem change_width (A : Grid F) (l : Stack) (x : Atlas F) (p i : ℕ) :
    width (change A l x p i) = width x := rfl

theorem Loaded.add (h : Loaded A l x V) (f : i ∉ V)
    (b : v ∈ Ico (width x) (2*width x)) (g : (tree x).2 v = 0) :
    Loaded A l (add A l x v i) (insert i V) := by
  refine ⟨h.pos,?_,?_,(h.ready.edit v (i+1)).repair⟩
  · intro j t
    change store (posAt x) i v j ∈ Ico (width x) (2*width x)
    by_cases m : j = i
    · simpa [m] using b
    rw [store_other _ _ m]
    exact h.bound _ ((mem_insert.mp t).resolve_left m)
  intro p m j
  change store (tree x).2 v (i+1) p = j+1 ↔ j ∈ insert i V ∧ store (posAt x) i v j = p
  have k := h.on p m j
  by_cases e : p = v <;> by_cases r : j = i <;> simp_all [store] <;> grind

theorem Loaded.drop (h : Loaded A l x V) (f : i ∈ V) :
    Loaded A l (del A l x i) (V.erase i) := by
  refine ⟨h.pos,fun j t => h.bound j (mem_of_mem_erase t),?_,
    (h.ready.edit (posAt x i) 0).repair⟩
  intro p m j
  change store (tree x).2 (posAt x i) 0 p = j+1 ↔ j ∈ V.erase i ∧ posAt x j = p
  have k := h.on p m j
  have y := h.on p m i
  by_cases e : p = posAt x i <;> simp_all [store] <;> grind

theorem del_subset (A : Grid F) (l : Stack) (x : Atlas F) (i v : ℕ) :
    part (tree (del A l x i)) v ⊆ part (tree x) v := by
  intro j m
  obtain ⟨p,b,a,k⟩ := mem_part.mp m
  refine mem_part.mpr ⟨p,b,a,?_⟩
  change store (tree x).2 (posAt x i) 0 p = j+1 at k
  by_cases t : p = posAt x i
  · simp [t] at k
  rwa [store_other _ _ t] at k

end NR15.Root.DNS.RangeCheck
