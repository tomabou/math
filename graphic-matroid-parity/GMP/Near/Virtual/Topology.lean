import GMP.Near.Virtual.Scan

/-!
# Moving along the retained ancestor chain
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Near.Sample

def Child (a : Tape) (z : Journal) (u v : ℕ) :=
  Live a v ∧ 0 < u ∧ parent z v = u

def side (s : Store) (a : Tape) (u v : ℕ) :=
  decide (middle s (idAt a u) ≤ (node s (idAt a v)).first)

def Neighbor (s : Store) (a : Tape) (z : Journal) (u : ℕ) (d : Bool) (v : ℕ) :=
  Child a z u v ∧ side s a u v = d

variable {s : Store} {a : Tape} {R N K H u v w i j r : ℕ} {z : Journal}

theorem Child.upper (c : Child a z u v) (h : Linked s a R N K H z) : Upper s a v u := by
  obtain ⟨live,pos,rfl⟩ := c
  exact (h.link live).active pos.ne'

theorem Child.immediate (c : Child a z u v) (h : Linked s a R N K H z)
    (hw : Live a w) (up : Strict s a w v) : Above s a w u := by
  obtain ⟨live,_,rfl⟩ := c
  exact (h.link live).predecessor.above (show Upper s a v w from ⟨hw,up⟩)

theorem Child.depth_eq (c : Child a z u v) (h : Linked s a R N K H z) :
    depth z v = depth z u+1 := by
  obtain ⟨live,pos,rfl⟩ := c
  exact (h.link live).depth_parent pos.ne'

theorem Linked.parent_of (h : Linked s a R N K H z) (hu : Live a u)
    (hv : Live a v) (up : Strict s a u v) :
    Child a z (parent z v) v ∧ Above s a u (parent z v) := by
  obtain ⟨live,anc⟩ := (h.link hv).predecessor.2 u ⟨hu,up⟩
  exact ⟨⟨hv,h.reg.positive live.1,rfl⟩,anc⟩

theorem Linked.chain {v : ℕ} (h : Linked s a R N K H z) (hu : Live a u)
    (hv : Live a v) (up : Strict s a u v) :
    depth z u < depth z v ∧ ∃ w, Child a z u w ∧ Above s a w v := by
  obtain ⟨c,anc⟩ := h.parent_of hu hv up
  have eq := c.depth_eq h
  by_cases same : u = parent z v
  · subst u
    exact ⟨by omega,v,c,Above.refl ..⟩
  obtain ⟨live,above⟩ := c.upper h
  obtain ⟨lt,w,cw,rest⟩ := Linked.chain h hu live ⟨anc,same⟩
  exact ⟨by omega,w,cw,rest.trans above.1⟩
termination_by depth z v
decreasing_by omega

theorem Linked.le_depth (h : Linked s a R N K H z) (hu : Live a u)
    (hv : Live a v) (up : Above s a u v) : depth z u ≤ depth z v := by
  by_cases eq : u = v
  · exact (congrArg (depth z) eq).le
  exact (h.chain hu hv ⟨up,eq⟩).1.le

theorem Linked.eq_depth (h : Linked s a R N K H z) (hu : Live a u)
    (hv : Live a v) (up : Above s a u v) (le : depth z v ≤ depth z u) : u = v := by
  by_contra ne
  exact (h.chain hu hv ⟨up,ne⟩).1.not_ge le

theorem Linked.depth_bound (h : Linked s a R N K H z) (hu : Live a u) : depth z u ≤ H :=
  (h.link hu).bound.trans (h.reg.tree.height _ (h.reg.valid hu).2)

theorem Linked.root_above (h : Linked s a R N K H z) (hu : Live a u) :
    Above s a (owner a u+1) u := by
  have valid := h.reg.valid hu
  have root := h.reg.root _ valid.1
  have top : idAt a (owner a u+1) = K := by rw [idAt,root]
  refine ⟨?_,?_⟩
  · rw [owner,root]
  rw [top]
  exact h.reg.tree.all valid.2

theorem Linked.root_iff (h : Linked s a R N K H z) (hu : Live a u) :
    parent z u = 0 ↔ idAt a u = K := by
  constructor
  · intro none
    have live := h.reg.root_live (h.reg.valid hu).1
    have eq : owner a u+1 = u := by
      by_contra ne
      have c := (h.parent_of live hu ⟨h.root_above hu,ne⟩).1
      exact c.2.1.ne' none
    exact (congrArg (idAt a) eq.symm).trans (congrArg Prod.snd (h.reg.root _ (h.reg.valid hu).1))
  intro root
  by_contra ne
  obtain ⟨live,up⟩ := (h.link hu).active ne
  have all := h.reg.tree.all (h.reg.valid live).2
  rw [← root] at all
  exact up.2 (up.1.antisymm ⟨up.1.1.symm,all⟩ h.reg live hu)

theorem Linked.depth_root (h : Linked s a R N K H z) (hu : Live a u) :
    depth z u = 0 ↔ idAt a u = K := by
  rw [← h.root_iff hu,(h.link hu).step]
  simp [nextDepth]

theorem Strict.port (up : Strict s a u v) (reg : Registry s R N K H a)
    (hu : Live a u) (hv : Live a v) :
    N < idAt a u ∧
      ancestor s (Near.port s (idAt a u) (side s a u v)) (idAt a v) := by
  have p := (reg.valid hu).2
  have q := (reg.valid hv).2
  have ne := up.distinct reg hu hv
  have big := reg.tree.branch p q up.1.2 ne
  have start := reg.tree.start q
  refine ⟨big,?_⟩
  rcases reg.tree.either p q up.1.2 ne with left|right
  · have lt := ((reg.tree.left p big).mp (left.owns start)).2
    simpa [Near.port,side,lt.not_ge] using left
  have le := ((reg.tree.right p big).mp (right.owns start)).2
  simpa [Near.port,side,le] using right

theorem Strict.direction (up : Strict s a u v) (reg : Registry s R N K H a)
    (hu : Live a u) (hv : Live a v) (own : owns s (idAt a v) i) :
    decide (middle s (idAt a u) ≤ i) = side s a u v := by
  obtain ⟨big,anc⟩ := up.port reg hu hv
  exact ((reg.tree.direction (reg.valid hu).2 big _).mp (anc.owns own)).2

end GMP.Near.Virtual
