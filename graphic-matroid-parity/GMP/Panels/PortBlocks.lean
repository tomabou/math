import GMP.Panels.RawFiber

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Face.Stair Sum
open scoped Classical

variable {v w : h.Port Q D} {p : h.Loose} {J : h.Peak}

theorem carved (me : e ∈ t.dummy) :
    ∃ i, h.Outer i ∧ t.block e.1 = h.bud i ∧ t.block e.2 = h.bud i := by
  obtain ⟨K,cut,m,_⟩ := h.guarded.attached _ me
  obtain ⟨i,hi,sub⟩ := h.raw_outer cut
  have eq := ((h.mem_top hi).mp (sub m)).1
  exact ⟨i,hi,eq,((h.tips _ me).2.1 _ (h.walls.own _ me)).symm.trans eq⟩

theorem outside_source (hi : h.Outer i) (z : Fin n) :
    unitRow m (2*m+n) z ∉ h.members i := by
  intro mem
  rcases h.census hi.1.1 mem with ⟨_,_,eq⟩|d
  · cases eq
  · exact h.no_source_dummy z d

theorem source_not_bud (hi : h.Outer i) (z : Fin n) :
    unitRow m (2*m+n) z ≠ h.bud i :=
  fun eq => h.no_source_dummy z ⟨_,(h.split hi.1.1).1,.inr eq⟩

theorem scope_belongs (mem : x ∈ h.scope Q D v) (hi : h.Outer i) (mx : x ∈ h.members i) :
    ∃ J : h.Peak, ∃ g : 0 < h.lengths Q (.inl J), J.val = i ∧ v = .inr (.inl ⟨.inl J,g⟩) := by
  rcases v with ⟨J|p,g⟩|⟨J|p,g⟩|z
  · obtain rfl : x = h.bud J.val := mem_singleton.mp mem
    exact (h.outside (h.peak J) _ (h.frame.date.member hi.1.1) mx).elim
  · obtain rfl : x = .inl (p.val,false) := mem_singleton.mp mem
    exact (h.outside_pair p hi _ mx).elim
  · exact ⟨J,g,h.common_top (h.peak J) hi (mem_inter.mp mem).1 mx,rfl⟩
  · obtain rfl : x = .inl (p.val,true) := mem_singleton.mp mem
    exact (h.outside_pair p hi _ mx).elim
  · obtain rfl : x = unitRow m (2*m+n) z.val := mem_singleton.mp mem
    exact (h.outside_source hi _ mx).elim

theorem scope_bud (mem : h.bud i ∈ h.scope Q D v) (hi : h.Outer i) :
    ∃ J : h.Peak, ∃ g : 0 < h.lengths Q (.inl J), J.val = i ∧ v = .inl ⟨.inl J,g⟩ := by
  rcases v with ⟨J|p,g⟩|⟨J|p,g⟩|z
  · have e : h.bud i = h.bud J.val := mem_singleton.mp mem
    exact ⟨J,g,(h.same_top hi (h.peak J) e).symm,rfl⟩
  · exact (h.vertex_not_bud hi _ _ (mem_singleton.mp mem).symm).elim
  · exact (h.outside hi _ (h.frame.date.member (h.peak J).1.1) (mem_inter.mp mem).1).elim
  · exact (h.vertex_not_bud hi _ _ (mem_singleton.mp mem).symm).elim
  · exact (h.source_not_bud hi _ (mem_singleton.mp mem).symm).elim

theorem scope_unique (l : x ∈ h.scope Q D v) (r : x ∈ h.scope Q D w) : v = w := by
  by_cases shell : ∃ i, h.Outer i ∧ t.block x = h.bud i
  · obtain ⟨i,hi,eq⟩ := shell
    rcases (h.in_block hi).mp eq with mx|rfl
    · obtain ⟨J,g,a,rfl⟩ := h.scope_belongs l hi mx
      obtain ⟨K,b,c,rfl⟩ := h.scope_belongs r hi mx
      have := Subtype.ext (a.trans c.symm)
      subst K
      rfl
    · obtain ⟨J,g,a,rfl⟩ := h.scope_bud l hi
      obtain ⟨K,b,c,rfl⟩ := h.scope_bud r hi
      have := Subtype.ext (a.trans c.symm)
      subst K
      rfl
  have simple (v : h.Port Q D) (m : x ∈ h.scope Q D v) :
      (∃ p : h.Loose, ∃ g : 0 < h.lengths Q (.inr p), x = .inl (p.val,false) ∧ v = .inl ⟨.inr p,g⟩) ∨
      (∃ p : h.Loose, ∃ g : 0 < h.lengths Q (.inr p), x = .inl (p.val,true) ∧
         v = .inr (.inl ⟨.inr p,g⟩)) ∨
      (∃ z : ↥D, x = unitRow _ _ z.val ∧ v = .inr (.inr z)) := by
    rcases v with ⟨J|p,g⟩|⟨J|p,g⟩|z
    · exact (shell ⟨_,h.peak J,(h.in_block (h.peak J)).mpr (.inr (mem_singleton.mp m))⟩).elim
    · exact .inl ⟨_,_,mem_singleton.mp m,rfl⟩
    · exact (shell ⟨_,h.peak J,((h.mem_top (h.peak J)).mp (mem_inter.mp m).1).1⟩).elim
    · exact .inr (.inl ⟨_,_,mem_singleton.mp m,rfl⟩)
    · exact .inr (.inr ⟨_,mem_singleton.mp m,rfl⟩)
  rcases simple v l with ⟨p,g,rfl,rfl⟩|⟨p,g,rfl,rfl⟩|⟨p,rfl,rfl⟩ <;>
    rcases simple w r with ⟨q,b,e,rfl⟩|⟨q,b,e,rfl⟩|⟨q,e,rfl⟩ <;>
      simp [unitRow] at e <;> subst q <;> rfl

end GMP.Panels.FrozenChart
