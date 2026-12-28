import GMP.Reduction.Array.Order
import GMP.Time.Scale

/-!
# Union by component size on two scalar arrays

The proof-only color of each vertex is its representative. Only parent
indices and component sizes are stored. Nonroot sizes are retained at
the instant the vertex ceases to be a root. Every link at least doubles
this size, giving the logarithmic lookup bound without path compression.
-/

namespace GMP.Greedy

open GMP.Cost GMP.Reduction.ArrayCode Finset

abbrev Color (n : ℕ) := Fin n → Fin n

variable {n : ℕ} {d : Cells} {c : Color n} {a b v : Fin n}

def redirect (a b x : Fin n) := if x = a then b else x

def merge (c : Color n) (a b : Fin n) : Color n := fun x => redirect a b (c x)

def component (c : Color n) (a : Fin n) := univ.filter (fun x => c x = a)

@[simp] theorem mem_component {x : Fin n} :
    x ∈ component c a ↔ c x = a := by simp [component]

theorem component_id (a : Fin n) : component id a = {a} := by
  ext
  simp

theorem component_merge (c : Color n) (a b : Fin n) :
    component (merge c a b) b = component c a ∪ component c b := by
  ext x
  simp only [mem_component,mem_union,merge,redirect]
  by_cases e : c x = a <;> simp [e]

theorem component_card (c : Color n) (ne : a ≠ b) :
    (component (merge c a b) b).card = (component c a).card + (component c b).card := by
  rw [component_merge]
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun x hx hy =>
    ne ((mem_component.mp hx).symm.trans (mem_component.mp hy))

theorem component_other (c : Color n) (ea : v ≠ a) (eb : v ≠ b) :
    component (merge c a b) v = component c v := by
  ext x
  simp only [mem_component,merge,redirect]
  by_cases e : c x = a
  · simp [e,ea.symm,eb.symm]
  simp [e]

def weight (d : Cells) (v : Fin n) := load d.2 v.val

/-- A partition represented by parent pointers and sizes. -/
structure Valid (c : Color n) (d : Cells) : Prop where
  space : d.1.size = n
  width : d.2.size = n
  fixed : ∀ v, c (c v) = c v
  positive : ∀ v : Fin n, 0 < weight d v
  bounded : ∀ v : Fin n, weight d v ≤ n
  root : ∀ v, c v = v → load d.1 v.val = v.val ∧ weight d v = (component c v).card
  link : ∀ v, c v ≠ v → ∃ w, load d.1 v.val = w.val ∧ c w = c v ∧
    2 * weight d v ≤ weight d w

def start (n : ℕ) : Run Cells :=
  Cost.bind (Reduction.ArrayCode.tabulate n ret) fun parents =>
  Cost.bind (alloc n 1) fun weights => ret (parents,weights)

theorem start_spec (n : ℕ) :
    Valid (id : Color n) (start n).1 ∧ (start n).2 ≤ 6+10*n := by
  obtain ⟨h,contents,cost⟩ := tabulate_spec n ret (c := 0) (fun _ _ => le_rfl)
  have one (v : Fin n) :
      weight ((Reduction.ArrayCode.tabulate n ret).1,Array.replicate n 1) v = 1 := by
    simp [weight,load,v.isLt]
  simp only [start,Cost.bind,alloc,ret]
  refine ⟨⟨h,Array.size_replicate,fun _ => rfl,?_,?_,?_,?_⟩,by omega⟩
  · intro v
    rw [one]
    decide
  · intro v
    rw [one]
    exact v.pos
  · intro v _
    exact ⟨contents v.val v.isLt,by rw [one,component_id,card_singleton]⟩
  · intro v ne
    exact (ne rfl).elim

/-- The direction is precomputed. The smaller root is the first argument. -/
def attach (d : Cells) (a b : ℕ) : Run Cells :=
  Cost.bind (Cost.read d.2 a 0) fun x =>
  Cost.bind (Cost.read d.2 b 0) fun y =>
  Cost.bind (Cost.add x y) fun sum =>
  Cost.bind (Cost.write d.1 a b) fun p =>
  Cost.bind (Cost.write d.2 b sum) fun w => ret (p,w)

theorem attach_cost (d : Cells) (a b : ℕ) : (attach d a b).2 = 10 := rfl

theorem Valid.parent_update (h : Valid c d) (a b v : Fin n) :
    load (attach d a.val b.val).1.1 v.val =
      if v = a then b.val else load d.1 v.val := by
  change load (d.1.setIfInBounds a.val b.val) v.val = _
  rw [load_write _ _ _ _ (by rw [h.space]; exact a.isLt)]
  simp [eq_comm,Fin.ext_iff]

theorem Valid.weight_update (h : Valid c d) (a b v : Fin n) :
    weight (attach d a.val b.val).1 v =
      if v = b then weight d a + weight d b else weight d v := by
  change load (d.2.setIfInBounds b.val (weight d a + weight d b)) v.val = _
  rw [load_write _ _ _ _ (by rw [h.width]; exact b.isLt)]
  simp [weight,eq_comm,Fin.ext_iff]

theorem Valid.attach (h : Valid c d) (ha : c a = a) (hb : c b = b)
    (ne : a ≠ b) (small : weight d a ≤ weight d b) :
    Valid (merge c a b) (Greedy.attach d a.val b.val).1 := by
  have larger (v : Fin n) :
      weight d v ≤ weight (Greedy.attach d a.val b.val).1 v := by
    rw [h.weight_update]
    split
    · next eq => rw [eq]; exact Nat.le_add_left _ _
    exact le_rfl
  have new : weight (Greedy.attach d a.val b.val).1 b =
      (component (merge c a b) b).card := by
    rw [h.weight_update,ite_eq_left rfl,(h.root _ ha).2,(h.root _ hb).2,component_card c ne]
  have atA : merge c a b a = b := by simp [merge,redirect,ha]
  have atB : merge c a b b = b := by simp [merge,redirect,hb,ne.symm]
  refine ⟨Array.size_setIfInBounds.trans h.space,Array.size_setIfInBounds.trans h.width,
    ?_,fun v => (h.positive v).trans_le (larger v),?_,?_,?_⟩
  · intro v
    by_cases he : c v = a
    · rw [show merge c a b v = b by simp [merge,redirect,he]]
      exact atB
    simp [merge,redirect,he,h.fixed]
  · intro v
    by_cases e : v = b
    · subst v
      rw [new]
      simpa using card_le_univ (component (merge c a b) b)
    rw [h.weight_update,ite_eq_right e]
    exact h.bounded _
  · intro v hv
    have va : v ≠ a := by rintro rfl; exact ne (hv.symm.trans atA)
    have old : c v = v := by
      by_cases e : c v = a
      · have eq : b = v := by simpa [merge,redirect,e] using hv
        rw [← eq,hb]
      simpa [merge,redirect,e] using hv
    rw [h.parent_update,ite_eq_right va]
    refine ⟨(h.root _ old).1,?_⟩
    by_cases e : v = b
    · exact e.symm ▸ new
    rw [h.weight_update,ite_eq_right e,component_other c va e]
    exact (h.root _ old).2
  · intro v hv
    rw [h.parent_update]
    by_cases e : v = a
    · subst v
      refine ⟨b,ite_eq_left rfl,atB.trans atA.symm,?_⟩
      rw [h.weight_update,ite_eq_right ne,h.weight_update,ite_eq_left rfl]
      omega
    have old : c v ≠ v := by
      intro r
      exact hv (by simp [merge,redirect,r,e])
    obtain ⟨w,hw,eq,step⟩ := h.link _ old
    refine ⟨w,(ite_eq_right e).trans hw,congrArg (redirect a b) eq,?_⟩
    have vb : v ≠ b := by rintro rfl; exact hv atB
    rw [h.weight_update,ite_eq_right vb]
    exact step.trans (larger w)

end GMP.Greedy
