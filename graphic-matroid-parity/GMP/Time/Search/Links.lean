import GMP.Time.Search.SlotsCut

/-!
# Attaching exposed children

The scratch position zero can be overwritten. Write both the seed
and its port, and both slots of every item on the roll, then clear
the seed. All pending child links are processed once.
-/

namespace GMP.Search.Cuts.Links

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input GMP.Search.Union

abbrev Work := (ℕ × Cells) × Cells

def one (z : Roll.Item × Work) : Run Work :=
  Cost.bind (Cost.read z.2.1.2 z.1.1 0) fun p =>
  Cost.bind (Cost.edit (((p,z.2.1),z.2.2)) z.1.1 z.2.1.1) fun u =>
  Cost.edit (u.1.2,u.2) u.1.1 u.1.2.1

theorem one_checked : Checked Bit one := by certify_cost

def each := Each.run one Roll.blank

theorem each_checked : Checked Bit each :=
  Each.checked (.pair .index (.pair .index .bit)) one_checked _

def attach (z : (ℕ × Roll.Data) × Work) : Run (Roll.Data × Work) :=
  Cost.bind (Cost.frame one (z.1,(z.1.1,0,false),z.2)) fun v =>
  Cost.bind (Cost.frame each (v.1.1,v.1.2,v.2)) fun u =>
  Cost.bind (Cost.edit ((u.2.1,u.2.2.1),u.2.2.2) u.1 0) fun q =>
  ret (q.1.1,q.1.2,q.2)

theorem attach_checked : Checked Bit attach := by
  certify_cost [one_checked,each_checked]

variable {i : ℕ} {a p : Cells}

def tagged (j : ℕ) (p a : Cells) (x : ℕ) :=
  (a.setIfInBounds x j).setIfInBounds (elt p x) j

theorem one_eq (j x l : ℕ) (r : Bool) (p a : Cells) :
    one ((x,l,r),(j,p),a) = (((j,p),tagged j p a x),5) := rfl

@[simp] theorem tagged_size (j : ℕ) (p a : Cells) (x : ℕ) :
    (tagged j p a x).size = a.size := by simp [tagged]

theorem tagged_read (j x : ℕ) (p : Cells) (hi : i < a.size) :
    elt (tagged j p a x) i =
      if i = x ∨ i = elt p x then j else elt a i := by
  rw [tagged,get_write _ _ _ _ (by simpa),get_write _ _ _ _ hi]
  split_ifs <;> tauto

variable {n m : ℕ} {xs : List (Node n m)} {lev : Node n m → ℕ} {live : Node n m → Bool}

def includes (p : Cells) (xs : List (Node n m)) (i : ℕ) :=
  ∃ x ∈ xs, i = num x ∨ i = elt p (num x)

def outline (p : Cells) (xs : List (Node n m)) (b : Node n m) (i : ℕ) :=
  i ≠ num b ∧ includes p (b::xs) i

open scoped Classical in
theorem all (j : ℕ) (p a : Cells) :
    let u := Each.applyAll one (xs.map (Roll.mark lev live)) ((j,p),a)
    u.1.1 = (j,p) ∧ u.1.2.size = a.size ∧ u.2 = 6*xs.length ∧
      ∀ i < a.size, elt u.1.2 i = if includes p xs i then j else elt a i := by
  induction xs generalizing a with
  | nil => simp [Each.applyAll,ret,includes]
  | cons x xs ih =>
    obtain ⟨v,s,c,h⟩ := ih (tagged j p a (num x))
    simp only [List.map_cons,Roll.mark,Each.applyAll,one_eq,Cost.bind,List.length_cons]
    refine ⟨v,s.trans (tagged_size ..),by omega,?_⟩
    intro i hi
    rw [h _ (by simpa),tagged_read _ _ _ hi]
    have e : includes p (x::xs) i ↔ (i = num x ∨ i = elt p (num x)) ∨ includes p xs i := by
      simp [includes]
    split_ifs <;> tauto

open scoped Classical in
theorem attach_spec (b : Node n m) (j : ℕ) (p a : Cells) :
    let r := Roll.encode lev live xs
    let u := attach ((num b,r),(j,p),a)
    u.1.1 = r ∧ u.1.2.1 = (j,p) ∧ u.1.2.2.size = a.size ∧ u.2 = 13+9*xs.length ∧
      ∀ i < a.size, elt u.1.2.2 i = if i = num b then 0 else if outline p xs b i then j else elt a i := by
  obtain ⟨v,s,c,h⟩ := all (xs := xs) (lev := lev) (live := live) j p (tagged j p a (num b))
  rw [tagged_size] at s
  simp only [attach,Roll.encode,Cost.frame,one_eq,Cost.bind,each,Each.run_eq,Cost.edit,
    Cost.write,ret,List.size_toArray,List.length_map,Array.size_setIfInBounds]
  refine ⟨trivial,v,s,by omega,?_⟩
  intro i hi
  rw [get_write _ _ _ _ (by rwa [s]),h _ (by simpa),tagged_read _ _ _ hi]
  have e : outline p xs b i ↔ i ≠ num b ∧
      ((i = num b ∨ i = elt p (num b)) ∨ includes p xs i) := by simp [outline,includes]
  split_ifs <;> tauto

end GMP.Search.Cuts.Links
