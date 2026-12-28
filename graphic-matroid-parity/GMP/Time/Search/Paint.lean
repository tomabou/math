import GMP.Time.Search.Tags

/-!
# Entering an arrival list into the register

Use source zero only at initialization, when each arriving vertex
names its own source. Every later list has a single old source.
-/

namespace GMP.Search.Tags

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input

def color (z : ℕ × Roll.Item) : Run Entry :=
  branch (Cost.eq z.1 0)
    (fun _ => ret (Entry.root z.2.1))
    (fun _ => ret (Entry.member z.1 z.2.2.1 z.2.2.2))

theorem color_checked : Expr Bit color := by
  unfold color Entry.root Entry.member
  certify_cost

theorem color_eq (i j k : ℕ) (l : Bool) :
    color (i,j,k,l) = ((if i = 0 then Entry.root j else Entry.member i k l),2) := by
  by_cases e : i = 0 <;> simp [color,branch,Cost.eq,e,ret]

def fill (z : Roll.Item × ℕ × Table) : Run (ℕ × Table) :=
  Cost.bind (color (z.2.1,z.1)) fun v =>
  Cost.edit z.2 z.1.1 v

theorem fill_checked : Checked Bit fill := by certify_cost [color_checked]

def paint := Each.run fill Roll.blank

theorem paint_checked : Checked Bit paint :=
  Each.checked (.pair .index (.pair .index .bit)) fill_checked _

theorem get_write (p : Table) (i : ℕ) (v : Entry) (j : ℕ) (h : j < p.size) :
    get (p.setIfInBounds i v) j = if j = i then v else get p j := by
  by_cases e : j = i
  · subst i; simp [get,h]
  simp [get,e,Ne.symm e]

variable {n m : ℕ} {z : Node n m} {xs : List (Node n m)}
  {lev : Node n m → ℕ} {live : Node n m → Bool} {p : Table}

def assign (i : ℕ) (lev : Node n m → ℕ) (live : Node n m → Bool) (z : Node n m) :=
  if i = 0 then Entry.root (num z) else Entry.member i (lev z) (live z)

theorem fill_eq (i : ℕ) (p : Table) (z : Node n m) :
    fill (Roll.mark lev live z,i,p) = ((i,p.setIfInBounds (num z) (assign i lev live z)),4) := by
  rw [fill,Roll.mark]
  simp only [color_eq,Cost.bind,Cost.edit,Cost.write]
  rfl

open scoped Classical in
theorem all (i : ℕ) (size : p.size = Tree.capacity n m) :
    let u := Each.applyAll fill (xs.map (Roll.mark lev live)) (i,p)
    u.1.1 = i ∧ u.1.2.size = Tree.capacity n m ∧ u.2 = 5*xs.length ∧
      ∀ z, get u.1.2 (num z) = if z ∈ xs then assign i lev live z else get p (num z) := by
  induction xs generalizing p with
  | nil => simp [Each.applyAll,ret,size]
  | cons x xs ih =>
    obtain ⟨e,s,c,hs⟩ := ih (p := p.setIfInBounds (num x) (assign i lev live x))
      (by simpa)
    simp only [List.map_cons,Each.applyAll,fill_eq,Cost.bind,List.length_cons]
    refine ⟨e,s,by omega,?_⟩
    intro z
    rw [hs,get_write _ _ _ _ (size.symm ▸ bound z)]
    by_cases a : z = x
    · subst x; simp
    simp [a,Names.injective.ne a]

open scoped Classical in
theorem paint_spec (i : ℕ) (size : p.size = Tree.capacity n m) :
    let r := Roll.encode lev live xs
    let u := paint (r,i,p)
    u.1.1 = r ∧ u.1.2.1 = i ∧ u.1.2.2.size = Tree.capacity n m ∧
      u.2 = 4+8*xs.length ∧ ∀ z, get u.1.2.2 (num z) =
        if z ∈ xs then assign i lev live z else get p (num z) := by
  obtain ⟨e,s,c,h⟩ := all (lev := lev) (live := live) (xs := xs) i size
  simp only [paint,Roll.encode,Each.run_eq,List.size_toArray,List.length_map]
  exact ⟨trivial,e,s,by omega,h⟩

end GMP.Search.Tags
