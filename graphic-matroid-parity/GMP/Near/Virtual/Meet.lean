import GMP.Near.Virtual.Topology

/-!
# Closure under common ancestors

Whenever the physical meet of two retained vertices differs from both
of them, the two lie on opposite sides of the meet. Both sides then
contain a sample. This prevents two virtual children on the same side.
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Near.Sample

structure Forest (s : Store) (a : Tape) (R N K H : ℕ) (z : Journal) : Prop
    extends Linked s a R N K H z where
  meet : ∀ {u v}, Live a u → Live a v → owner a u = owner a v →
    ∃ w, Live a w ∧ Above s a w u ∧ Above s a w v ∧
      ∀ i, Valid K i → ancestor s i (idAt a u) → ancestor s i (idAt a v) →
        ancestor s i (idAt a w)

variable {s : Store} {a t : Tape} {R N K H G u v w i j r : ℕ} {z : Journal} {d : Bool}

theorem retained_meet (h : Physical s N K H) (a : Chosen s t N K G r u)
    (b : Chosen s t N K G r v) (c : Common s K u v w) :
    Chosen s t N K G r w := by
  by_cases left : w = u
  · exact left.symm ▸ a
  by_cases right : w = v
  · exact right.symm ▸ b
  have big := h.branch c.valid a.1 c.left left
  have q := h.junction w big c.valid.2
  have x := a.mark h (fun eq => left (h.same c.valid a.1 c.left (eq.symm ▸ h.all c.valid)))
  have y := b.mark h (fun eq => right (h.same c.valid b.1 c.right (eq.symm ▸ h.all c.valid)))
  refine ⟨c.valid,.inr (.inr ⟨big,?_⟩)⟩
  rcases h.either c.valid a.1 c.left left with l|l <;>
    rcases h.either c.valid b.1 c.right right with m|m
  · exact ((q.left_lt h.toLayout c.valid).ne
      (h.same q.left c.valid (c.least _ q.left l m) (q.left_inside h.toLayout))).elim
  · exact ⟨x.up l,y.up m⟩
  · exact ⟨y.up m,x.up l⟩
  exact ((q.right_lt h.toLayout c.valid).ne
    (h.same q.right c.valid (c.least _ q.right l m) (q.right_inside h.toLayout))).elim

theorem forest (book : Ledger s t R N K H G a) (links : Linked s a R N K H z) :
    Forest s a R N K H z := by
  refine ⟨links,?_⟩
  intro u v hu hv eq
  have x := (book.recorded hu).2.1
  have y := (book.recorded hv).2.1
  rw [← eq] at y
  have c := book.tree.common _ x.1 _ y.1
  obtain ⟨w,hw,own,id⟩ := book.covers (book.registry.valid hu).1 (retained_meet book.tree x y c)
  refine ⟨w,hw,⟨own,?_⟩,⟨own.trans eq,?_⟩,?_⟩
  · rw [id]
    exact c.left
  · rw [id]
    exact c.right
  rw [id]
  exact c.least

theorem Neighbor.port (p : Neighbor s a z u d v) (h : Linked s a R N K H z) :
    N < idAt a u ∧ ancestor s (Near.port s (idAt a u) d) (idAt a v) := by
  obtain ⟨live,up⟩ := p.1.upper h
  rw [← p.2]
  exact up.port h.reg live p.1.1

theorem Neighbor.unique (p : Neighbor s a z u d v) (q : Neighbor s a z u d w)
    (h : Forest s a R N K H z) : v = w := by
  obtain ⟨hu,uv⟩ := p.1.upper h.toLinked
  obtain ⟨_,uw⟩ := q.1.upper h.toLinked
  obtain ⟨big,left⟩ := p.port h.toLinked
  have right := (q.port h.toLinked).2
  obtain ⟨x,hx,xv,xw,least⟩ := h.meet p.1.1 q.1.1 (uv.1.1.symm.trans uw.1.1)
  obtain ⟨good,child,lt⟩ := h.reg.tree.port (h.reg.valid hu).2 big d
  have desc := least _ good left right
  have notAbove (up : Above s a x u) : False :=
    lt.ne (h.reg.tree.same good (h.reg.valid hu).2 (desc.trans up.2) child)
  have a : x = v := by
    by_contra ne
    exact notAbove (p.1.immediate h.toLinked hx ⟨xv,ne⟩)
  have b : x = w := by
    by_contra ne
    exact notAbove (q.1.immediate h.toLinked hx ⟨xw,ne⟩)
  exact a.symm.trans b

theorem Forest.below (h : Forest s a R N K H z) (hu : Live a u) (hv : Live a v)
    (big : N < idAt a u) (eq : owner a u = owner a v)
    (anc : ancestor s (Near.port s (idAt a u) d) (idAt a v)) :
    ∃ w, Neighbor s a z u d w ∧ Above s a w v := by
  obtain ⟨ok,child,lt⟩ := h.reg.tree.port (h.reg.valid hu).2 big d
  have ne : u ≠ v := by
    rintro rfl
    exact lt.ne (h.reg.tree.same ok (h.reg.valid hu).2 anc child)
  obtain ⟨w,c,a'⟩ := (h.chain hu hv ⟨⟨eq,child.trans anc⟩,ne⟩).2
  have own := h.reg.tree.start (h.reg.valid hv).2
  have dir := ((h.reg.tree.direction (h.reg.valid hu).2 big d).mp (anc.owns own)).2
  refine ⟨w,⟨c,?_⟩,a'⟩
  exact ((c.upper h.toLinked).2.direction h.reg hu c.1 (a'.2.owns own)).symm.trans dir

end GMP.Near.Virtual
