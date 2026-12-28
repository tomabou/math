import GMP.Near.Tiny.Stale

/-!
# Merging two local names from the same global class
-/

namespace GMP.Near.Tiny.Site

variable {E : Type} {S : Bins.Snapshot E} {a : Site} {s i j n ref x y z : ℕ}
    {q : Packet} {r : Reply}

theorem Merged.origin (h : a.Merged s y z n) (hj : j < a.length)
    (eq : a.shade n j = z) : a.shade s j = y ∨ a.shade s j = z := by
  rw [h j hj] at eq
  split at eq <;> simp_all only [or_true,true_or]

theorem Merged.outside (h : a.Merged s y z n) (hj : j < a.length)
    (ne : a.shade n j ≠ z) : a.shade s j = a.shade n j := by
  have eq := h j hj
  split at eq
  · contradiction
  exact eq.symm

theorem Block.represented (b : a.Block S ref s x) : x = 0 ∨ x ∈ a.colors s := by
  by_cases eq : x = 0
  · exact Or.inl eq
  obtain ⟨_,j,hj,val,_⟩ := b.resolve_left eq
  exact Or.inr (colors_iff.mpr ⟨j,pending_iff.mpr ⟨hj,by omega⟩,val⟩)

theorem Block.merge (b : a.Block S ref s x) (h : a.Local S s)
    (hi : i < a.length) (pos : 0 < a.shade s i)
    (bad : 0 < ref ∧ S.color (a.row i) = S.key ref)
    (target : z = nextColor x (a.shade s i))
    (new : Positions a.d a.lib a.owner n) (change : a.Merged s (a.shade s i) z n) :
    a.Local S n ∧ a.Block S ref n z := by
  have nz : 0 < z := by rw [target,nextColor]; split <;> omega
  have uniform (j) (hj : j < a.length) (eq : a.shade n j = z) :
      S.color (a.row j) = S.key ref := by
    have orig : a.shade s j = a.shade s i ∨ a.shade s j = x := by
      rcases change.origin hj eq with e|e
      · exact Or.inl e
      rw [target,nextColor] at e
      split at e
      · exact Or.inl e
      exact Or.inr e
    rcases orig with e|e
    · exact (h.same i hi j hj pos e.symm).symm.trans bad.2
    have ne : x ≠ 0 := by
      by_contra ex
      rw [target,nextColor,ite_eq_left ex] at eq
      rw [change j hj,e,ite_eq_right (by omega : x ≠ a.shade s i)] at eq
      omega
    exact (b.forbidden h hj (by omega) e).2
  refine ⟨⟨h.width,new,?_,?_⟩,Or.inr ⟨bad.1,i,hi,?_,bad.2⟩⟩
  · intro j hj live
    rw [change j hj]
    split
    · exact nz
    exact h.live _ hj live
  · intro j hj k hk yes eq
    by_cases same : a.shade n j = z
    · exact (uniform j hj same).trans (uniform k hk (eq.symm.trans same)).symm
    have left := change.outside hj same
    have right := change.outside hk (fun e => same (eq.trans e))
    exact h.same _ hj _ hk (left.symm ▸ yes) (left.trans (eq.trans right.symm))
  rw [change i hi,ite_eq_left rfl]

theorem Local.joined (h : a.Local S q.1) (c : Candidate a.d q r i)
    (pos : 0 < a.shade q.1 i) :
    Positions a.d a.lib a.owner r.2.2.1 ∧
      a.Merged q.1 (a.shade q.1 i) r.2.2.2 r.2.2.1 := by
  have eq (j) (hj : j < a.d.1) :
      a.shade r.2.2.1 j = if a.shade q.1 j = a.shade q.1 i then r.2.2.2 else a.shade q.1 j := by
    have v := c.merge.shade _ hj
    rw [c.exclusion]
    simp only [modify,change,ite_true,renew] at v
    exact v
  refine ⟨⟨c.merge.width,?_,fun j hj t ht => (c.merge.position j (hj.trans_le h.width) t ht).trans
    (h.pos.rank j hj t ht)⟩,fun j hj => eq j (hj.trans_le h.width)⟩
  intro j hj high
  change a.shade r.2.2.1 j = 0
  have zero : a.shade q.1 j = 0 := h.pos.high _ hj high
  rw [eq j hj,zero,ite_eq_right pos.ne]

end GMP.Near.Tiny.Site
