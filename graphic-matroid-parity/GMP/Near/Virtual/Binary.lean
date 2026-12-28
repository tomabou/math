import GMP.Near.Virtual.Scatter

/-!
# Correctness of the binary child table
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Cost GMP.Reduction.ArrayCode GMP.Near.Sample

structure Binary (s : Store) (a : Tape) (R N K H : ℕ) (z : Journal) (c : Tape) : Prop
    extends Forest s a R N K H z where
  get : ∀ {u d v}, 0 < v → (child c u d = v ↔ Neighbor s a z u d v)

def Assigned (s : Store) (a : Tape) (z : Journal) (j : ℕ) (c : Tape) :=
  c.size = a.size ∧ ∀ u d v, 0 < v →
    (child c u d = v ↔ v < j ∧ Neighbor s a z u d v)

variable {s : Store} {a t c : Tape} {R N K H G u v w i j r : ℕ} {z : Journal} {d e : Bool}

theorem Assigned.start (s : Store) (a : Tape) (z : Journal) :
    Assigned s a z 0 (Array.replicate a.size (0,0)) := by
  refine ⟨Array.size_replicate,?_⟩
  intro u d v pos
  by_cases lt : u < a.size
  · simp [child,item,lt,pos.ne]
  simp [child,item,Array.getElem?_eq_none (by simpa using le_of_not_gt lt :
    (Array.replicate a.size ((0,0) : Token)).size ≤ u),pos.ne]

theorem child_set (lt : i < c.size) (u j : ℕ) (d e : Bool) :
    child (c.setIfInBounds i (replace (item c i) d j)) u e =
      if i = u ∧ d = e then j else child c u e := by
  by_cases eq : i = u
  · subst u
    cases d <;> cases e <;> simp [child,item,replace,lt]
  simp [child,item,eq]

theorem Assigned.step (st : Assigned s a z j c) (h : Forest s a R N K H z) :
    Assigned s a z (j+1) (populate s a z c j) := by
  simp only [populate]
  split
  next idle =>
    refine ⟨st.1,?_⟩
    intro u d v pos
    rw [st.2 u d v pos]
    refine ⟨fun p => ⟨p.1.trans (Nat.lt_succ_self _),p.2⟩,?_⟩
    rintro ⟨lt,p⟩
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with same|old
    · subst v
      exact (idle.elim p.1.1 (fun zero => p.1.2.1.ne' (p.1.2.2.symm.trans zero))).elim
    exact ⟨old,p⟩
  next go =>
    have live : Live a j := fun zero => go (.inl zero)
    have nz : parent z j ≠ 0 := fun zero => go (.inr zero)
    have add : Child a z (parent z j) j := ⟨live,Nat.pos_of_ne_zero nz,rfl⟩
    have lt := (add.upper h.toLinked).1.bound.trans_eq st.1.symm
    refine ⟨Array.size_setIfInBounds.trans st.1,?_⟩
    intro u d v pos
    rw [child_set lt]
    split
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      have fresh : Neighbor s a z (parent z j) (side s a (parent z j) j) j := ⟨add,rfl⟩
      exact ⟨fun same => same ▸ ⟨Nat.lt_succ_self _,fresh⟩,fun p => fresh.unique p.2 h⟩
    next diff =>
      rw [st.2 u d v pos]
      refine ⟨fun p => ⟨p.1.trans (Nat.lt_succ_self _),p.2⟩,?_⟩
      rintro ⟨lt,p⟩
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with same|old
      · subst v
        exact (diff ⟨p.1.2.2,by rw [p.1.2.2,p.2]⟩).elim
      exact ⟨old,p⟩

theorem scatter_spec (h : Forest s a R N K H z) :
    let y := scatter (s,a,z)
    Binary s a R N K H z y.1 ∧ y.2 ≤ 5+30*a.size := by
  have work (j) (_ : j < a.size) c (st : Assigned s a z j c) :
      Assigned s a z (j+1) (scatterCell j (s,a,z) c).1 ∧ (scatterCell j (s,a,z) c).2 ≤ 25 := by
    obtain ⟨eq,cost⟩ := cell_spec s a z c j
    exact ⟨eq.symm ▸ st.step h,cost⟩
  obtain ⟨p,cost⟩ := loop_bound (Assigned s a z) (Assigned.start ..) work
  refine ⟨⟨h,?_⟩,?_⟩
  · intro u d v pos
    exact (p.2 u d v pos).trans ⟨And.right,fun v => ⟨v.1.1.bound,v⟩⟩
  simp only [scatter,Cost.bind,Cost.size,alloc]
  omega

theorem Binary.child_live (h : Binary s a R N K H z c) (pos : 0 < child c u d) :
    Live a (child c u d) := ((h.get pos).mp rfl).1.1

theorem Binary.child_id (h : Binary s a R N K H z c) (p : Neighbor s a z u d v) :
    child c u d = v := (h.get (h.reg.positive p.1.1)).mpr p

theorem Binary.descend (h : Binary s a R N K H z c) (hu : Live a u) (hv : Live a v)
    (big : N < idAt a u) (eq : owner a u = owner a v)
    (anc : ancestor s (Near.port s (idAt a u) d) (idAt a v)) :
    0 < child c u d ∧ Above s a (child c u d) v := by
  obtain ⟨w,p,q⟩ := h.below hu hv big eq anc
  rw [h.child_id p]
  exact ⟨h.reg.positive p.1.1,q⟩

end GMP.Near.Virtual
