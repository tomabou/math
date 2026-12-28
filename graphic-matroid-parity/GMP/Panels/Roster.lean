import GMP.Panels.Links
import GMP.Panels.Labels

/-!
# Relating the registry arrays to a mathematical partition

The row names of all levels can share a single interval. The color
array can be addressed by any row name, including the name of a
retired color. The lists include individually deleted positions.
-/

namespace GMP.Panels.Colors

open GMP.Cost

variable {n : ℕ} {u : Front (Fin n)} {s t : Store} {c d : Fin n}
  {i j : Fin n} {x y : ℕ} {xs ys : List (Fin n)}

structure Class (u : Front (Fin n)) (s : Store) (c : Fin n)
    (x : ℕ) (xs : List (Fin n)) : Prop where
  header : s.2[c.val]? = some (x,xs.length)
  linked : Linked s.1 u.keep c x xs
  distinct : xs.Nodup
  members : ∀ i, i ∈ xs ↔ u.tint i = c

def Rep (u : Front (Fin n)) (s : Store) : Prop :=
  ∀ c, ∃ x xs, Class u s c x xs

theorem Class.length (h : Class u s (u.tint i) x xs) : xs.length = u.width i := by
  rw [← List.toFinset_card_of_nodup h.distinct,Front.width]
  congr 1
  ext z
  simp [h.members]

theorem Class.disjoint (l : Class u s c x xs) (r : Class u s d y ys) (hne : c ≠ d) :
    xs.Disjoint ys := by
  rw [List.disjoint_left]
  exact fun i hi hj => hne (((l.members i).mp hi).symm.trans ((r.members i).mp hj))

theorem Class.inBounds (h : Class u s c x xs) : c.val < s.2.size :=
  (Array.getElem?_eq_some_iff.mp h.header).choose

theorem Rep.find (h : Rep u s) (i : Fin n) :
    ∃ j, s.1[i.val]? = some (u.keep i,(u.tint i).val,j) := by
  obtain ⟨_,_,l⟩ := h (u.tint i)
  exact l.linked.find ((l.members _).mpr rfl)

theorem Rep.read (h : Rep u s) (i : Fin n) :
    (Cost.read s.1 i.val (false,0,0)).1.1 = u.keep i ∧
    (Cost.read s.1 i.val (false,0,0)).1.2.1 = (u.tint i).val := by
  obtain ⟨_,hi⟩ := h.find i
  simp [Cost.read,hi]

theorem Rep.size (h : Rep u s) (i : Fin n) :
    (Cost.read s.2 (u.tint i).val (0,0)).1.2 = u.width i := by
  obtain ⟨_,_,l⟩ := h (u.tint i)
  simp [Cost.read,l.header,l.length]

/-- Read just two row cells to rule out a request. -/
def test (p : Store × ℕ × ℕ) : Run Bool :=
  Cost.bind (read p.1.1 p.2.1 (false,0,0)) fun a =>
  Cost.bind (read p.1.1 p.2.2 (false,0,0)) fun b =>
  Cost.bind (conj a.1 b.1) fun both =>
  Cost.bind (Cost.eq a.2.1 b.2.1) fun same =>
  Cost.bind (neg same) fun diff =>
  conj both diff

theorem test_expr : Expr Bit test := by certify_cost

theorem test_cost (p : Store × ℕ × ℕ) : (test p).2 = 11 := by rfl

theorem Rep.test (h : Rep u s) (i j : Fin n) :
    (Colors.test (s,i.val,j.val)).1 = true ↔ u.Request i j := by
  obtain ⟨_,hi⟩ := h.find i
  obtain ⟨_,hj⟩ := h.find j
  simp [Colors.test,Cost.read,hi,hj,conj,Cost.eq,neg,Front.Request,and_assoc,Fin.val_inj]

/-- Set one pending bit to false without unlinking the row. -/
def erase (p : Store × ℕ) : Run Store :=
  Cost.bind (read p.1.1 p.2 (false,0,0)) fun a =>
  let z := edit (p.1.2,p.1.1) p.2 (false,a.2)
  ((z.1.2,z.1.1),z.2)

theorem erase_checked : Checked Bit erase := by certify_cost

theorem erase_cost (p : Store × ℕ) : (erase p).2 = 3 := rfl

theorem Rep.erase (h : Rep u s) (i : Fin n) :
    Rep (u.erase i) (Colors.erase (s,i.val)).1 := by
  obtain ⟨y,hy⟩ := h.find i
  have bound := (Array.getElem?_eq_some_iff.mp hy).choose
  intro c
  obtain ⟨x,xs,l⟩ := h c
  refine ⟨x,xs,l.header,l.linked.transfer ?_,l.distinct,l.members⟩
  intro j _ z hz
  by_cases e : j = i
  · subst j
    rw [hy] at hz
    obtain ⟨eq,rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj hz)).2
    have entry := (Array.getElem?_eq_some_iff.mp hy).choose_spec
    simp [Colors.erase,Cost.read,entry,edit,write,bound,Front.erase,eq]
  · have ne : i.val ≠ j.val := fun eq => e (Fin.ext eq.symm)
    simp [Colors.erase,Cost.read,hy,edit,write,
      ne,Front.erase,e,hz]

end GMP.Panels.Colors
