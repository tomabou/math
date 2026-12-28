import GMP.Time.Search.OrbitLabel

/-!
# Transporting the activation and component histories
-/

namespace GMP.Search.Orbit

open Mini

variable {p : Line} {s a b : SetOf} {t o dt : ℕ} {L R : MergeTree} {f g : Names}

theorem Label.fuse (u : Label p a L o f) (v : Label p b R (o+L.count) g)
    (l : L.Valid) (r : R.Valid) (c : Cut p s a b t) (d : Date p s a b dt) :
    Label p s (.join dt L R) o (paste (o+L.count) f g) := by
  have list := u.list.join v.list c.disjoint c.divides
  have low : ∀ {z}, z ∈ L.cells o → ∀ {i}, z.Contains i →
      paste (o+L.count) f g i = f i := by
    intro z hz i hi
    exact ite_eq_left (hi.2.trans_le (MergeTree.bounds l hz).2.2.2.1)
  have high : ∀ {z}, z ∈ R.cells (o+L.count) → ∀ {i}, z.Contains i →
      paste (o+L.count) f g i = g i := by
    intro z hz i hi
    exact ite_eq_right ((MergeTree.bounds r hz).1.trans hi.1).not_gt
  refine ⟨list,?_,?_⟩
  · intro z hz i hi
    simp only [MergeTree.cells,Finset.mem_insert,Finset.mem_union] at hz
    rcases hz with rfl|h|h
    · exact d.mature _ (list.image hi)
    · rw [low h hi]
      exact u.born _ h _ hi
    rw [high h hi]
    exact v.born _ h _ hi
  intro z hz i j e q hq
  simp only [MergeTree.cells,Finset.mem_insert,Finset.mem_union] at hz
  rcases hz with rfl|h|h
  · obtain ⟨pi,pj,y⟩ := e
    simp only [Cell.Contains] at pi pj
    simp only at y
    unfold paste
    rcases y with ⟨a',b'⟩|⟨a',b'⟩
    · rw [ite_eq_left a',ite_eq_right b'.not_gt]
      exact d.touch (u.list.image ⟨pi.1,a'⟩) (v.list.image (by unfold span; omega)) q hq
    rw [ite_eq_right b'.not_gt,ite_eq_left a']
    have w := d.touch (u.list.image ⟨pj.1,a'⟩)
      (v.list.image (i:=i) (by unfold span; omega)) q hq
    exact ⟨fun g => w.mp ((p.equiv _ hq).symm g),fun g => (p.equiv _ hq).symm (w.mpr g)⟩
  · rw [low h e.1,low h e.2.1]
    exact u.when _ h _ _ e q hq
  rw [high h e.1,high h e.2.1]
  exact v.when _ h _ _ e q hq

theorem Built.join (u : Built p a L) (v : Built p b R)
    (c : Cut p s a b t) (h : R.count ≤ L.count) :
    ∃ T, Built p s T := by
  obtain ⟨d,r,x,y⟩ := c.date u.early v.early
  refine ⟨.join d L R,⟨u.valid,v.valid,x,y,h⟩,?_,r.first,?_⟩
  · rw [MergeTree.count,u.size,v.size,c.sum]
  intro o
  obtain ⟨f,m⟩ := u.labels o
  obtain ⟨g,n⟩ := v.labels (o+L.count)
  exact ⟨_,m.fuse n u.valid v.valid c r⟩

end GMP.Search.Orbit

